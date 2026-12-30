module

public import Network.Cover
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! A periodic extension for solving ODEs. Constants here may depend on the field.
They are used for existence and smooth dependence only. -/

open scoped NNReal

variable {p m : ℕ} {n : Dims p m} {Z : Set (Fast n)} {f : Field n}

theorem periodic_fderiv {g : Field n} (hg : Differentiable ℝ (lifted g))
    {d : Lift n} (hd : wrap d = 0) (u : State n) :
    fderiv ℝ (lifted g) (u + (d, 0)) = fderiv ℝ (lifted g) u := by
  have h := HasFDerivAt.comp u (f := fun v : State n => v + (d, 0))
    (hg (u + (d, 0))).hasFDerivAt ((hasFDerivAt_id (𝕜 := ℝ) u).add_const (d, 0))
  simpa only [Function.comp_def, lifted_shift g hd, ContinuousLinearMap.comp_id] using h.fderiv.symm

theorem move_to_cover {K : Set (Lift n)} (hK : ∀ x : Phase n, ∃ z ∈ K, wrap z = x)
    (u : State n) : ∃ d : Lift n, wrap d = 0 ∧ (u + (d, 0)).1 ∈ K := by
  obtain ⟨z,hz,he⟩ := hK (wrap u.1)
  exact ⟨z - u.1, by simp [he], by simpa [add_comm] using hz⟩

theorem periodic_bounded {F : Type} [NormedAddCommGroup F] {g : State n → F}
    (hc : Continuous g) (hz : IsCompact Z)
    (hper : ∀ d : Lift n, wrap d = 0 → ∀ u : State n, g (u + (d, 0)) = g u)
    (hs : ∀ u : State n, u.2 ∉ Z → g u = 0) :
    ∃ R : ℝ≥0, ∀ u, ‖g u‖ ≤ R := by
  obtain ⟨K,hK,hcov⟩ := compact_cover n
  obtain ⟨R,hR⟩ := (hK.prod hz).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨R.toNNReal, fun u => ?_⟩
  by_cases hu : u.2 ∈ Z
  · obtain ⟨d, hd, hdu⟩ := move_to_cover hcov u
    rw [← hper d hd u]
    exact (hR _ ⟨hdu, by simpa⟩).trans (Real.le_coe_toNNReal R)
  · rw [hs u hu, norm_zero]
    exact R.toNNReal.coe_nonneg

theorem C1Near.collar (h : C1Near Z f) (hz : IsCompact Z) :
    ∃ V : Set (Fast n), IsOpen V ∧ Z ⊆ V ∧
      ∀ u ∈ tube V, ContDiffAt ℝ 1 (lifted f) u := by
  obtain ⟨O, ho, ht, hc⟩ := h
  obtain ⟨K,hK,hcov⟩ := compact_cover n
  obtain ⟨_, V, _, hV, hk, hzV, hsub⟩ :=
    generalized_tube_lemma hK hz ho (fun _ hu => ht hu.2)
  refine ⟨V, hV, hzV, fun u hu => ?_⟩
  obtain ⟨d, hd, hdu⟩ := move_to_cover hcov u
  have hu' : u + (d, 0) ∈ O :=
    hsub ⟨hk hdu, by simpa using (show u.2 ∈ V from hu)⟩
  have hcomp := ContDiffAt.comp u (f := fun v : State n => v + (d, 0))
    (hc.contDiffAt (ho.mem_nhds hu')) (contDiffAt_id.add contDiffAt_const)
  simpa only [Function.comp_def, lifted_shift f hd] using hcomp

/-- The lifted auxiliary equation is global. The last field is a germ equality
at every point of the closed tube, including the boundary. -/
structure Extension (ε : ℝ) (f : Field n) (Z : Set (Fast n)) where
  g : Field n
  K : ℝ≥0
  R : ℝ≥0
  smooth : ContDiff ℝ 1 (lifted g)
  lip : LipschitzWith K (lifted g)
  bound : ∀ u, ‖lifted g u‖ ≤ R
  near : ∀ u ∈ tube Z, lifted g =ᶠ[𝓝 u] velocity ε f

theorem exists_extension (ε : ℝ) (hf : C1Near Z f) (hz : IsCompact Z) :
    Nonempty (Extension ε f Z) := by
  obtain ⟨V,hV,hZV,hc⟩ := (hf.rescale ε).collar hz
  obtain ⟨L,hL,hZL,hLV⟩ := exists_compact_between hz hV hZV
  obtain ⟨T,hT,hZT,hTL⟩ := exists_compact_between hz isOpen_interior hZL
  obtain ⟨φ,hφ,_,hs,hφ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) isOpen_interior hT.isClosed hTL
  let g : Field n := fun x z => φ z • rescale ε f x z
  have hoff (u : State n) (hu : u.2 ∉ L) :
      lifted g =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [(hL.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hu] with v hv
    have h0 : φ v.2 = 0 := Function.notMem_support.mp (by
      rw [hs]
      exact fun h => hv (interior_subset h))
    simp only [lifted, g, h0, zero_smul]
  have hcg : ContDiff ℝ 1 (lifted g) := by
    refine contDiff_iff_contDiffAt.mpr fun u => ?_
    by_cases hu : u.2 ∈ L
    · have hcφ : ContDiff ℝ 1 φ := by simpa using hφ
      exact (hcφ.comp contDiff_snd).contDiffAt.smul (hc u (hLV hu))
    · exact contDiffAt_const.congr_of_eventuallyEq (hoff u hu)
  obtain ⟨R,hR⟩ := periodic_bounded hcg.continuous hL
    (fun _ hd => lifted_shift g hd) (fun u hu => (hoff u hu).self_of_nhds)
  have hd := hcg.differentiable one_ne_zero
  obtain ⟨K,hK⟩ := periodic_bounded (hcg.continuous_fderiv one_ne_zero) hL
    (fun _ hd' => periodic_fderiv hd hd') (fun u hu => by
      rw [(hoff u hu).fderiv_eq, fderiv_const_apply])
  refine ⟨g, K, R, hcg, lipschitzWith_of_nnNorm_fderiv_le hd (fun u => ?_), hR, ?_⟩
  · exact_mod_cast hK u
  · intro u hu
    filter_upwards [(isOpen_interior.preimage continuous_snd).mem_nhds (hZT hu)] with v hv
    have h1 : φ v.2 = 1 := (hφ1 _).mp (interior_subset hv)
    change φ v.2 • velocity ε f v = velocity ε f v
    rw [h1, one_smul]

end DirectedFastSlow

end
