module

public import Network.PlanarSlope

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Variations in fast directions at the equilibrium. The real part stays
zero and the imaginary vertical error evolves by the exact matrix exponential. -/

namespace Example

variable {p m : ℕ} [NeZero m] {d : Data p m} {σ s : ℝ} {ψ : Graph (uniform p m 2)}
  {S : Matrix (Fin m) (Fin p) ℝ}

theorem fast_real_zero (hd : d.Valid) (hs : 0 < σ)
    (e : Extension d.ε (planeField d σ) (d.product _)) (w : Fin m → ℝ) (ht : 0 ≤ s) :
    fastVal 0 (e.tangent (origin d) s (0,imag p w)).2 = 0 := by
  let v := fun t => e.tangent (origin d) t (0,imag p w)
  let R := fun t => fastVal 0 (v t).2
  have hd' (t : ℝ) (_ : 0 ≤ t) : HasDerivAt R ((-d.loss.D) *ᵥ R t) t := by
    have h := e.tangent_deriv (origin d) (0,imag p w) t
    rw [origin_flow hd] at h
    have h' : HasDerivAt R (fastVal 0 (fderiv ℝ (lifted e.g) (origin d) (v t)).2) t :=
      hasDerivAt_pi.mpr (fast_deriv h 0)
    rw [origin_real hd hs] at h'
    rw [neg_mulVec]
    exact h'
  have hr : R 0 = 0 := by simp [R,v]
  simpa only [linearFlow,mulVec_zero,R,v] using linearFlow_unique hr hd' ht

theorem fast_imag_error (hd : d.Valid) (hs : 0 < σ)
    (e : Extension d.ε (planeField d σ) (d.product _)) (hS : d.bounds.Riccati S)
    (w : Fin m → ℝ) (ht : 0 ≤ s) :
    let v := e.tangent (origin d) s (0,imag p w)
    fastVal 1 v.2 - S *ᵥ slowVal v.1 = linearFlow (-d.bounds.H S) w s := by
  let v := fun t => e.tangent (origin d) t (0,imag p w)
  let X := fun t => slowVal (v t).1
  let Y := fun t => fastVal 1 (v t).2
  let Z := fun t => Y t - S *ᵥ X t
  have h₀ : Z 0 = w := by simp [Z,X,Y,v]
  refine linearFlow_unique h₀ ?_ ht
  intro t _
  have h := e.tangent_deriv (origin d) (0,imag p w) t
  rw [origin_flow hd] at h
  have hx : HasDerivAt X (slowVal (fderiv ℝ (lifted e.g) (origin d) (v t)).1) t :=
    hasDerivAt_pi.mpr (slow_deriv h)
  have hy : HasDerivAt Y (fastVal 1 (fderiv ℝ (lifted e.g) (origin d) (v t)).2) t :=
    hasDerivAt_pi.mpr (fast_deriv h 1)
  rw [origin_slow hd hs] at hx
  rw [origin_im hd hs] at hy
  have hz : HasDerivAt (fun r => S *ᵥ X r)
      (S *ᵥ (-(d.bounds.A *ᵥ X t + d.bounds.U *ᵥ Y t))) t :=
    hasDerivAt_pi.mpr (mulVec_deriv (hasDerivAt_pi.mp hx) S)
  rw [show Z t = -(S *ᵥ X t - Y t) by rw [neg_sub],mulVec_neg,hS.action,neg_sub,
    sub_eq_add_neg,neg_sub,add_comm]
  rw [mulVec_neg] at hz
  have hh := hy.fun_sub hz
  rw [sub_neg_eq_add] at hh
  exact hh

theorem fast_vertical (hd : d.Valid) (hs : 0 < σ)
    (e : Extension d.ε (planeField d σ) (d.product _)) (hS : d.bounds.Riccati S)
    (he : ∀ v, slopeMap ψ 0 (ofSlow m 2 v) = imag p (S *ᵥ v))
    (w : Fin m → ℝ) (ht : 0 ≤ s) :
    deviationRate ψ (origin d) (e.tangent (origin d) s (0,imag p w)) =
      imag p (linearFlow (-d.bounds.H S) w s) := by
  let v := e.tangent (origin d) s (0,imag p w)
  have h : v.1 = ofSlow m 2 (slowVal v.1) := slowVal_injective rfl
  change v.2 - slopeMap ψ 0 v.1 = _
  rw [h,he]
  apply plane_eq_imag
  · change fastVal 0 v.2 - fastVal 0 (imag p (S *ᵥ slowVal v.1)) = 0
    rw [real_imag,sub_zero]
    exact fast_real_zero hd hs e w ht
  · exact fast_imag_error hd hs e hS w ht

end Example

end DirectedFastSlow

end
