module

public import Network.FastVariation

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! A single family of forward solutions works simultaneously for
every fixed observation time. The perturbations lie on the prescribed circles. -/

namespace Example

variable {p m : ℕ} [NeZero m] {d : Data p m} {σ s : ℝ} {ψ : Graph (uniform p m 2)}
  {S : Matrix (Fin m) (Fin p) ℝ}

def perturbed (d : Data p m) (w : Fin m → ℝ) (δ : ℝ) : State (uniform p m 2) :=
  (0,fastStep p d.radii w δ)

theorem perturbed_zero (hd : d.Valid) (w) : perturbed d w 0 = origin d := by
  apply Prod.ext
  · rfl
  funext i
  ext j
  fin_cases j <;> simp [perturbed,fastStep,origin,Real.sqrt_sq (hd.radii_pos i).le]

theorem perturbed_mem (hd : d.Valid) (w) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), perturbed d w δ ∈ tube (d.product _) := by
  have h (i : Fin m) : ∀ᶠ δ in 𝓝[>] (0:ℝ), (δ * w i)^2 ≤ (d.radii i)^2 := by
    have hc : Continuous (fun δ : ℝ => (δ * w i)^2) := by fun_prop
    exact hc.continuousWithinAt.tendsto.eventually
      (ge_mem_nhds (by simpa using pow_pos (hd.radii_pos i) 2))
  filter_upwards [eventually_all.mpr h] with δ hδ
  refine zero_balls.mpr fun i => le_of_sq_le_sq ?_ (hd.radii_pos i).le
  simp [plane_sq,perturbed,fastStep,Real.sq_sqrt (sub_nonneg.mpr (hδ i))]

theorem perturbed_deriv (hd : d.Valid) (w) :
    HasDerivAt (perturbed d w) (0,imag p w) 0 := by
  have hz : HasDerivAt (fun δ => (perturbed d w δ).2) (imag p w) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply plane_deriv
    · have h : HasDerivAt (fun δ : ℝ => d.radii i ^ 2 - (δ * w i) ^ 2) 0 0 := by
        simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (w i)).pow 2).const_sub (d.radii i ^ 2)
      have hr := h.sqrt (by simpa using pow_ne_zero 2 (hd.radii_pos i).ne')
      rw [zero_div] at hr
      exact hr
    · have h := (hasDerivAt_id' (0:ℝ)).mul_const (w i)
      rw [one_mul] at h
      exact h
  exact (hasDerivAt_const 0 (0 : Lift (uniform p m 2))).prodMk hz

theorem fast_sharp (hd : d.Valid) (hs : 0 < σ)
    (e : Extension d.ε (planeField d σ) (d.product _)) (hS : d.bounds.Riccati S)
    (h0 : ψ 0 = zStar d) (hc : GraphC1 ψ)
    (he : ∀ v, slopeMap ψ 0 (ofSlow m 2 v) = imag p (S *ᵥ v))
    {w : Fin m → ℝ} (hw : 0 ≤ w) (ht : 0 ≤ s) :
    Tendsto (fun δ : ℝ => δ⁻¹ • errors ψ (e.flow (perturbed d w δ) s)) (𝓝[>] 0)
      (𝓝 (d.bounds.propagator S s *ᵥ w)) := by
  have hl := (hd.bounds_valid.H_metzler hS.1).linearFlow_nn hw ht
  have hy : HasDerivAt (fun δ => e.flow (perturbed d w δ) s)
      (e.tangent (origin d) s (0,imag p w)) 0 := by
    have h := (e.flow_strict (perturbed d w 0) s).hasFDerivAt.comp_hasDerivAt 0
      (perturbed_deriv hd w)
    rw [perturbed_zero hd] at h
    exact h
  have hy' := hc.deviation_deriv hy
  rw [perturbed_zero hd,origin_flow hd,fast_vertical hd hs e hS he w ht] at hy'
  have hz : deviation ψ (origin d) = 0 := by simp [deviation,origin,h0]
  have hu := hy'.tendsto_slope_zero_right
  simp only [perturbed_zero hd,origin_flow hd,hz,zero_add,sub_zero] at hu
  have hv := (cont_lengths.tendsto _).comp hu
  rw [lengths_imag _ hl] at hv
  rw [Bounds.propagator_eq]
  refine hv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  change 0 < δ at hδ
  rw [Function.comp_apply,lengths_smul,abs_of_pos (inv_pos.mpr hδ)]
  rfl

theorem plane_attains (hd : d.Valid) (hp : d.bounds.Passes) (ho : d.bounds.Ordered)
    (hs : PlaneSize d σ) (hi : InProduct d.ε (planeField d σ) (d.product _) ψ) :
    d.Attains d.bounds.least (planeField d σ) ψ := by
  have hf := (plane_global hd hs.small).admissible
  have hS := hd.bounds_valid.least_stable hp ho
  have hf' := hf.fast_product hd
  have hi' : InProduct 1 (rescale d.ε (planeField d σ)) (d.product _) ψ := by
    rw [inProduct_rescale]
    exact hi
  have hl := hi'.lift_slope hd.bounds_valid hS hf'
  have hc := hi'.graph_C1 hd.bounds_valid (hd.bounds_valid.iter_bounded hp ho) hf' hl
  have h0 := plane_graph_rest hd hp hs.small hi
  have he := plane_slope hc hl (plane_lower_slope hd hp hs hi hc)
  refine ⟨h0,?_,fun v hv => ⟨step_limit m hv,phase_sharp hc he hS.1.1 v hv⟩,?_⟩
  · exact (congrArg (planeField d σ 0) h0).trans (plane_rest hd σ)
  · intro w hw
    obtain ⟨e⟩ := exists_extension d.ε hf.1 (compact_balls _ _)
    refine ⟨fun δ => e.flow (perturbed d w δ),?_,fun s ht =>
      fast_sharp hd hs.small.1 e hS.1 h0 hc he hw ht⟩
    filter_upwards [perturbed_mem hd w] with δ hδ
    have hmem := e.flow_forward (hf.forward hd) hδ
    exact ⟨e.flow_zero _,e.flow_solves hmem,hmem⟩

end Example

end DirectedFastSlow

end
