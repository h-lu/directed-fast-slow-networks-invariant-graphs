module

public import Network.Flow
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Prescribed product invariance, including simultaneous active faces and tangencies. -/

variable {p m : ℕ} {n : Dims p m} {f : Field n} {d : Data p m}
variable {r : Fin m → ℝ}

theorem decreases_right {g : ℝ → ℝ} {t v : ℝ} (h : HasDerivAt g v t) (hv : v < 0) :
    ∀ᶠ s in 𝓝[>] t, g s < g t := by
  have hl := (hasDerivAt_iff_tendsto_slope.mp h).mono_left (nhdsGT_le_nhdsNE t)
  filter_upwards [hl.eventually (gt_mem_nhds hv), self_mem_nhdsWithin] with s hs hst
  have he : (g s - g t) / (s - t) < 0 := by
    rw [← slope_def_field]
    exact hs
  exact sub_neg.mp (by simpa only [zero_mul] using (div_lt_iff₀ (sub_pos.mpr hst)).mp he)

theorem fast_row_deriv {y : ℝ → State n} {v : State n} {t : ℝ} (h : HasDerivAt y v t)
    (i : Fin m) : HasDerivAt (fun s => (y s).2 i) (v.2 i) t := by
  have hs : HasDerivAt (fun s => (y s).2) v.2 t :=
    (ContinuousLinearMap.snd ℝ (Lift n) (Fast n)).hasFDerivAt.comp_hasDerivAt t h
  exact hasDerivAt_pi.mp hs i

theorem slow_row_deriv {y : ℝ → State n} {v : State n} {t : ℝ} (h : HasDerivAt y v t)
    (a : Fin p) : HasDerivAt (fun s => (y s).1 a) (v.1 a) t := by
  have hs : HasDerivAt (fun s => (y s).1) v.1 t :=
    (ContinuousLinearMap.fst ℝ (Lift n) (Fast n)).hasFDerivAt.comp_hasDerivAt t h
  exact hasDerivAt_pi.mp hs a

theorem zero_balls {z : Fast n} : z ∈ balls 0 r ↔ ∀ i, ‖z i‖ ≤ r i := by
  simp only [balls, mem_ofPred_eq, sub_zero, Pi.le_def, lengths]

theorem strict_invariance {v : State n → State n} {y : ℝ → State n}
    (hy : ∀ t, HasDerivAt y (v (y t)) t)
    (h0 : y 0 ∈ tube (balls 0 r))
    (hin : ∀ u ∈ tube (balls 0 r), ∀ i, ‖u.2 i‖ = r i → ⟪u.2 i, (v u).2 i⟫_ℝ < 0)
    (s : ℝ) (hs : 0 ≤ s) : y s ∈ tube (balls 0 r) := by
  have hcy := continuous_iff_continuousAt.mpr (fun t => (hy t).continuousAt)
  let T := y ⁻¹' tube (balls 0 r)
  have hT : IsClosed T := (closed_tube (compact_balls _ _).isClosed).preimage hcy
  suffices Icc 0 s ⊆ T from this (right_mem_Icc.mpr hs)
  apply (hT.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin h0
  rintro t ⟨ht, _⟩
  change ∀ᶠ u in 𝓝[>] t, (y u).2 ∈ balls 0 r
  simp only [zero_balls, eventually_all]
  intro i
  have hle := zero_balls.mp (show (y t).2 ∈ balls 0 r from ht) i
  have hder := fast_row_deriv (hy t) i
  rcases hle.eq_or_lt with he | hlt
  · have hlt' := mul_neg_of_pos_of_neg zero_lt_two (hin (y t) ht i he)
    filter_upwards [decreases_right hder.norm_sq hlt'] with u hu
    rw [← he]
    exact le_of_sq_le_sq hu.le (norm_nonneg _)
  · exact ((hder.continuousAt.norm.continuousWithinAt.tendsto).eventually
      (ge_mem_nhds hlt))

theorem Extension.keeps_balls {ε : ℝ} (e : Extension ε f (balls 0 r))
    (hr : ∀ i, 0 < r i)
    (hin : ∀ u ∈ tube (balls 0 r), ∀ i, ‖u.2 i‖ = r i →
      ⟪u.2 i, (velocity ε f u).2 i⟫_ℝ ≤ 0)
    {u : State n} (hu : u ∈ tube (balls 0 r)) (s : ℝ) (hs : 0 ≤ s) :
    e.flow u s ∈ tube (balls 0 r) := by
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 s) (e.flow_cont u).continuousOn
  let B := fun δ : ℝ => gronwallBound 0 (↑(e.K + 1) : ℝ) (δ * R) s
  have hB : Continuous B :=
    (gronwallBound_continuous_ε _ _ _).comp (continuous_id.mul continuous_const)
  have hB0 : B 0 = 0 := by simp only [B, zero_mul, gronwallBound_ε0_δ0]
  rw [← (closed_tube (compact_balls _ _).isClosed).closure_eq]
  refine Metric.mem_closure_iff.mpr fun η hη => ?_
  have hb : ∀ᶠ δ in 𝓝[>] (0 : ℝ), B δ < η :=
    (hB.continuousWithinAt.tendsto).eventually (gt_mem_nhds (hB0.trans_lt hη))
  obtain ⟨δ,hδ,hδ1,hδη⟩ := (eventually_mem_nhdsWithin.and <|
    (eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds zero_lt_one)).and hb).exists
  have hpos : 0 < δ := hδ
  let v := fun x : State n => lifted e.g x - δ • x
  have hlip : LipschitzWith (e.K + 1) v := by
    refine e.lip.sub (LipschitzWith.of_dist_le_mul ?_)
    intro x y
    rw [dist_smul₀, Real.norm_of_nonneg hpos.le, NNReal.coe_one, one_mul]
    exact mul_le_of_le_one_left dist_nonneg hδ1
  let y := ODE.globalSolution v hlip u
  have hy (t) : HasDerivAt y (v (y t)) t := ODE.hasDerivAt_globalSolution _ _ _ _
  have h0 : y 0 = u := ODE.globalSolution_zero _ _ _
  have hcy := continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt
  have hface : ∀ w ∈ tube (balls 0 r), ∀ i, ‖w.2 i‖ = r i →
      ⟪w.2 i, (v w).2 i⟫_ℝ < 0 := by
    intro w hw i hi
    change ⟪w.2 i, (lifted e.g w).2 i - δ • w.2 i⟫_ℝ < 0
    rw [e.on_tube hw, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hi]
    exact sub_neg.mpr ((hin w hw i hi).trans_lt (mul_pos hpos (pow_pos (hr i) 2)))
  refine ⟨y s, strict_invariance hy (h0.symm ▸ hu) hface s hs, lt_of_le_of_lt ?_ hδη⟩
  have hd := dist_le_of_approx_trajectories_ODE (v := fun _ => v)
    (a := 0) (b := s) (εf := δ * R) (εg := 0) (δ := 0)
    (f' := fun t => lifted e.g (e.flow u t)) (g' := fun t => v (y t))
    (fun _ => hlip) (e.flow_cont u).continuousOn
    (fun _ _ => (e.flow_deriv _ _).hasDerivWithinAt) (fun t ht => by
      simp only [v, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hpos.le]
      exact mul_le_mul_of_nonneg_left (hR t (Ico_subset_Icc_self ht)) hpos.le)
    hcy.continuousOn (fun _ _ => (hy _).hasDerivWithinAt) (fun _ _ => by simp)
    (by simp [h0]) s (right_mem_Icc.mpr hs)
  simpa only [B, sub_zero, add_zero] using hd

/-- The entire first conjunct of Theorem 1.3. No component test is required. -/
theorem Data.Admissible.forward [NeZero m] (hf : d.Admissible f) (hd : d.Valid) :
    Forward d.ε f (d.product n) := by
  obtain ⟨e⟩ := exists_extension d.ε hf.1 (compact_balls _ _)
  have hkeep : ∀ u ∈ tube (d.product n), ∀ s ≥ 0, e.flow u s ∈ tube (d.product n) :=
    fun _ hu => e.keeps_balls hd.radii_pos (fun u hz => hf.inward hd u.1 hz) hu
  constructor
  · exact fun u hu => ⟨e.flow u, e.flow_zero u, e.flow_solves (hkeep u hu), hkeep u hu⟩
  · intro s hs y hy h0
    have he := e.agree hy rfl (fun t ht h => h.symm ▸ hkeep _ h0 t ht.1)
    rw [he (right_mem_Icc.mpr hs)]
    exact hkeep _ h0 s hs

end DirectedFastSlow

end
