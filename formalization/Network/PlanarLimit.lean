module

public import Network.PhaseRay

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Limits of the graph histories along positive diagonal phase perturbations. -/

namespace Example

variable {p m : ℕ} [NeZero m] {d : Data p m} {σ : ℝ} {ψ : Graph (uniform p m 2)}
  {ι : Type} {l : Filter ι} [l.NeBot] {δ : ι → ℝ} {z : Fast (uniform p m 2)}

omit [l.NeBot] in
theorem plane_secant (hd : d.Valid)
    (hi : InProduct d.ε (planeField d σ) (d.product _) ψ)
    (he : ψ 0 = zStar d) (e : Extension d.ε (planeField d σ) (d.product _))
    (hδ : Tendsto δ l (𝓝[>] 0)) (hz : Tendsto (tangentRatio ψ ∘ δ) l (𝓝 z))
    (t : ℝ) :
    Tendsto (fun i => (δ i)⁻¹ • (e.flow (graphPoint ψ (δ i • ofSlow m 2 1)) (-t) - origin d))
      l (𝓝 (e.back (origin d) (ofSlow m 2 1,z) t)) := by
  let v := ofSlow (p := p) m 2 1
  have hu : graphPoint ψ 0 = origin d := by simp [graphPoint,wrap_zero,he,origin]
  have h₁ : Tendsto (fun i => graphPoint ψ (δ i • v)) l (𝓝 (origin d)) := by
    rw [← hu]
    refine (hi.1.continuous_point.tendsto 0).comp ?_
    simpa using (hδ.mono_right nhdsWithin_le_nhds).smul (tendsto_const_nhds (x := v))
  have h₂ : Tendsto (fun i => (δ i)⁻¹ • (graphPoint ψ (δ i • v) - origin d)) l (𝓝 (v,z)) := by
    have hx : Tendsto (fun i => (δ i)⁻¹ • (δ i • v - (0 : Lift (uniform p m 2)))) l (𝓝 v) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hδ.eventually self_mem_nhdsWithin] with i hi
      rw [sub_zero,inv_smul_smul₀ (show 0 < δ i from hi).ne']
    have hy : Tendsto (fun i => (δ i)⁻¹ • (ψ (wrap (δ i • v)) - zStar d)) l (𝓝 z) := by
      rw [← he]
      exact hz
    exact hx.prodMk_nhds hy
  have h := secant_limit (e.flow_strict (origin d) (-t)) h₁
    (tendsto_const_nhds (x := origin d)) h₂
  rw [origin_flow hd] at h
  exact h

theorem plane_positive (hd : d.Valid) (hp : d.bounds.Passes) (hs : PlaneSize d σ)
    (hi : InProduct d.ε (planeField d σ) (d.product _) ψ)
    (e : Extension d.ε (planeField d σ) (d.product _))
    (hδ : Tendsto δ l (𝓝[>] 0)) (hz : Tendsto (tangentRatio ψ ∘ δ) l (𝓝 z)) :
    let w := e.back (origin d) (ofSlow m 2 1,z)
    d.bounds.PositiveBack (fun t => slowVal (w t).1) (fun t => fastVal 1 (w t).2) := by
  let v := (ofSlow (p := p) m 2 1,z)
  let w := e.back (origin d) v
  have he := plane_graph_rest hd hp hs.small hi
  have hpos (t) (ht : 0 ≤ t) : 0 ≤ slowVal (w t).1 ∧ 0 ≤ fastVal 1 (w t).2 := by
    have hs' := plane_secant hd hi he e hδ hz t
    have hsmall : ∀ᶠ i in l, 0 < δ i ∧ δ i < topPhase :=
      (hδ.eventually self_mem_nhdsWithin).and
        ((hδ.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds topPhase_pos))
    let u := fun i => e.flow (graphPoint ψ (δ i • v.1)) (-t)
    constructor
    · refine ge_of_tendsto ((cont_slowVal.continuous.comp continuous_fst).tendsto _ |>.comp hs') ?_
      filter_upwards [hsmall] with i hi'
      change 0 ≤ (δ i)⁻¹ • (slowVal (u i).1 - slowVal (origin d).1)
      rw [origin,slowVal_zero,sub_zero]
      exact smul_nonneg (inv_nonneg.mpr hi'.1.le) (plane_past hd hs hi e hi'.1 hi'.2 t ht).1
    · refine ge_of_tendsto (((cont_fastVal 1).continuous.comp continuous_snd).tendsto _ |>.comp hs') ?_
      filter_upwards [hsmall] with i hi'
      change 0 ≤ (δ i)⁻¹ • (fastVal 1 (u i).2 - fastVal 1 (origin d).2)
      rw [origin,zStar_im,sub_zero]
      exact smul_nonneg (inv_nonneg.mpr hi'.1.le) (plane_past hd hs hi e hi'.1 hi'.2 t ht).2
  have hw (t) : HasDerivAt w (-(fderiv ℝ (lifted e.g) (origin d) (w t))) t := by
    simpa only [origin_flow hd,w] using e.back_deriv (origin d) v t
  refine ⟨by simp,fun t ht => (hpos t ht).1,fun t ht => (hpos t ht).2,?_,?_⟩
  · intro t _
    have h : HasDerivAt (fun r => slowVal (w r).1)
        (-slowVal (fderiv ℝ (lifted e.g) (origin d) (w t)).1) t :=
      hasDerivAt_pi.mpr (slow_deriv (hw t))
    rw [origin_slow hd hs.small.1,neg_neg] at h
    exact h
  · intro t _
    have h : HasDerivAt (fun r => fastVal 1 (w r).2)
        (-fastVal 1 (fderiv ℝ (lifted e.g) (origin d) (w t)).2) t :=
      hasDerivAt_pi.mpr (fast_deriv (hw t) 1)
    rw [origin_im hd hs.small.1,neg_sub] at h
    exact h

theorem plane_not_lip (hd : d.Valid) (hp : d.bounds.Passes) (hno : ¬d.bounds.Ordered)
    (hs : PlaneSize d σ) (hi : InProduct d.ε (planeField d σ) (d.product _) ψ) :
    NotLipAt ψ 0 := by
  by_contra h
  obtain ⟨δ,z,hδ,hz⟩ := tangent_subseq h
  obtain ⟨e⟩ := exists_extension d.ε (plane_global hd hs.small).admissible.1 (compact_balls _ _)
  have he := plane_positive hd hp hs hi e hδ hz
  exact hno ((he.bounded hd.bounds_valid).ordered hd.bounds_valid hp)

theorem plane_lower_slope (hd : d.Valid) (hp : d.bounds.Passes)
    (hs : PlaneSize d σ) (hi : InProduct d.ε (planeField d σ) (d.product _) ψ)
    (hc : GraphC1 ψ) :
    d.bounds.least *ᵥ 1 ≤ fastVal 1 (slopeMap ψ 0 (ofSlow m 2 1)) := by
  obtain ⟨e⟩ := exists_extension d.ε (plane_global hd hs.small).admissible.1 (compact_balls _ _)
  have he := plane_positive hd hp hs hi e (δ := id) tendsto_id (tangent_deriv_limit hc)
  simpa only [e.back_zero] using he.least_le hd.bounds_valid

end Example

end DirectedFastSlow

end
