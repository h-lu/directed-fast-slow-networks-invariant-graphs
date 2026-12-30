module

public import Network.Slope
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! The unmodified matrix exponential in the sharp vertical estimate. -/

variable {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} {x : Fin m → ℝ} {s : ℝ}

def linearFlow (M : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) (t : ℝ) :=
  NormedSpace.exp (t • M) *ᵥ x

@[simp] theorem linearFlow_zero (M : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) :
    linearFlow M x 0 = x := by simp [linearFlow]

open scoped Matrix.Norms.Operator in
theorem linearFlow_deriv (M : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (linearFlow M x) (M *ᵥ linearFlow M x t) t := by
  let L : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun A => A *ᵥ x
      map_add' := fun A B => add_mulVec A B x
      map_smul' := fun c A => smul_mulVec c A x }
  let P := LinearMap.toContinuousLinearMap L
  have h := P.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' M t)
  unfold linearFlow
  rw [mulVec_mulVec]
  exact h

theorem linearFlow_component (M : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) (t : ℝ) (i) :
    HasDerivAt (fun u => linearFlow M x u i) ((M *ᵥ linearFlow M x t) i) t :=
  hasDerivAt_pi.mp (linearFlow_deriv M x t) i

theorem linearFlow_unique {y : ℝ → Fin m → ℝ} (h0 : y 0 = x)
    (hd : ∀ t ≥ 0, HasDerivAt y (M *ᵥ y t) t) (hs : 0 ≤ s) :
    y s = linearFlow M x s := by
  let z := fun t => y t - linearFlow M x t
  have hz (t) (ht : 0 ≤ t) : HasDerivAt z (M *ᵥ z t) t := by
    unfold z
    rw [mulVec_sub]
    exact (hd t ht).fun_sub (linearFlow_deriv M x t)
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := z) (f' := fun t => M *ᵥ z t) (δ := 0) (ε := 0) (K := ‖matLin M‖)
    (fun t ht => (hz t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hz t ht.1).hasDerivWithinAt)
    (by simp [z,h0]) (fun t _ => by rw [add_zero]; exact (matLin M).le_opNorm _)
    s (right_mem_Icc.mpr hs)
  rw [gronwallBound_ε0_δ0] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

theorem Bounds.propagator_eq {p : ℕ} (b : Bounds p m) (S : Matrix (Fin m) (Fin p) ℝ) (t) (x) :
    b.propagator S t *ᵥ x = linearFlow (-b.H S) x t := by
  rw [propagator,linearFlow,neg_smul,smul_neg]

end DirectedFastSlow

end
