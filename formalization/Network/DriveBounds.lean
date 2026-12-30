module

public import Network.Drive

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Exact block derivative checks for the slow rows. -/

namespace Example

variable {p m q : ℕ} [NeZero q] {σ : ℝ} {d : Data p m}
variable {I : Set (Fin p)} {j : Fin q} {c : Fin m → ℝ} {f : Field (uniform p m q)}

def SlowRows (d : Data p m) (σ : ℝ) (I : Set (Fin p)) (j : Fin q) (c : Fin m → ℝ)
    (f : Field (uniform p m q)) : Prop :=
  ∀ x z, (f x z).1 = slowField d σ I j c x z

theorem SlowRows.ray (h : SlowRows d σ I j c f) (hs : 0 < σ)
    (y v : State (uniform p m q)) (a) :
    HasDerivAt (fun t : ℝ => (lifted f (y + t • v)).1 a 0)
      (driveDiff d σ I (slowVal y.1) (fastVal j y.2 - c) (slowVal v.1) (fastVal j v.2) a) 0 := by
  have h' := drive_deriv d hs I
    (x := fun t : ℝ => slowVal (y + t • v).1)
    (Y := fun t : ℝ => fastVal j (y + t • v).2 - c)
    (v := slowVal v.1) (w := fastVal j v.2)
    (slow_deriv (ray_deriv y v)) (fun i => (fast_deriv (ray_deriv y v) j i).sub_const (c i)) a
  simp only [zero_smul,add_zero] at h'
  simp only [lifted,h _ _,slowField_wrap]
  exact h'

theorem inputDiff_slow (d : Data p m) (σ : ℝ) (x : Fin p → ℝ) (Y : Fin m → ℝ)
    (a k : Fin p) (v : ℝ) :
    inputDiff d σ x Y (Pi.single k v) 0 a = offL d a k * (phi' σ (x k) * v) := by
  simp only [inputDiff, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single k]
  · rw [Pi.single_eq_same]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi, mul_zero,mul_zero]
  · simp

theorem inputDiff_fast (d : Data p m) (σ : ℝ) (x : Fin p → ℝ) (Y : Fin m → ℝ)
    (a : Fin p) (i : Fin m) (v : ℝ) :
    inputDiff d σ x Y 0 (Pi.single i v) a = d.P a i * (sat' σ (Y i) * v) := by
  simp only [inputDiff, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk, mul_zero,mul_zero]
  · simp

theorem slowVal_single (k : Fin p) (v : E 1) :
    slowVal (Pi.single k v : Lift (uniform p m q)) = Pi.single k (v 0) := by
  funext a
  by_cases h : a = k
  · subst a
    simp [slowVal]
  · simp [slowVal, Pi.single_eq_of_ne h]

theorem fastVal_single (j : Fin q) (i : Fin m) (v : E q) :
    fastVal j (Pi.single i v : Fast (uniform p m q)) = Pi.single i (v j) := by
  funext a
  by_cases h : a = i
  · subst a
    simp [fastVal]
  · simp [fastVal, Pi.single_eq_of_ne h]

theorem SlowRows.fx (h : SlowRows d σ I j c f) (hs : 0 < σ)
    {y : State (uniform p m q)} (hd : DifferentiableAt ℝ (lifted f) y)
    (a k : Fin p) (v : E 1) :
    Fx f y a k v 0 = driveDiff d σ I (slowVal y.1) (fastVal j y.2 - c)
      (Pi.single k (v 0)) 0 a := by
  have he := (get_deriv (ray_Fx hd a k v) 0).unique (h.ray hs y (Pi.single k v,0) a)
  simpa only [slowVal_single, fastVal_zero] using he

theorem SlowRows.fz (h : SlowRows d σ I j c f) (hs : 0 < σ)
    {y : State (uniform p m q)} (hd : DifferentiableAt ℝ (lifted f) y)
    (a : Fin p) (i : Fin m) (v : E q) :
    Fz f y a i v 0 = driveDiff d σ I (slowVal y.1) (fastVal j y.2 - c)
      0 (Pi.single i (v j)) a := by
  have he := (get_deriv (ray_Fz hd a i v) 0).unique (h.ray hs y (0,Pi.single i v) a)
  simpa only [fastVal_single, slowVal_zero] using he

theorem gate_mul_le {x d k v r : ℝ} (hd : 0 ≤ d) (hk : |k| ≤ 1) (hv : |v| ≤ r) :
    |-(gate x * (d * (k * v)))| ≤ d * r := by
  rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg hd, abs_of_nonneg (gate_bounds x).1]
  apply (mul_le_of_le_one_left (by positivity) (gate_bounds x).2).trans
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) hk).trans hv) hd

theorem SlowRows.bounds (h : SlowRows d σ I j c f) (hs : Small d σ) (hd : d.Valid)
    {y : State (uniform p m q)} (hf : DifferentiableAt ℝ (lifted f) y) :
    (∀ a (v : E 1), -d.L a a * ‖v‖ ^ 2 ≤ ⟪v, Fx f y a a v⟫_ℝ) ∧
    (∀ a k, k ≠ a → ‖Fx f y a k‖ ≤ d.L a k) ∧
    (∀ a i, ‖Fz f y a i‖ ≤ d.P a i) := by
  obtain ⟨hL, hP⟩ : Nonneg d.L ∧ Nonneg d.P := ⟨hd.2.2.2.1,hd.2.2.2.2.2.1⟩
  refine ⟨fun a v => ?_,fun a k hk => ?_,fun a i => ?_⟩
  · rw [inner_one, h.fx hs.1 hf, norm_one, sq_abs]
    by_cases ha : a ∈ I
    · simp only [driveDiff,ite_eq_left ha, inputDiff_slow, Pi.single_eq_same, offL, ite_true,
        zero_mul,mul_zero,add_zero]
      have hdiag := diag_upper (input_abs hd hs (slowVal y.1) (fastVal j y.2 - c) a)
        (slowVal y.1 a)
      linarith only [mul_le_mul_of_nonneg_right hdiag (sq_nonneg (v 0))]
    · simp only [driveDiff,ite_eq_right ha,mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hL a a)) (sq_nonneg _)
  · apply ContinuousLinearMap.opNorm_le_bound _ (hL a k)
    intro v
    rw [norm_one, h.fx hs.1 hf, norm_one]
    by_cases ha : a ∈ I
    · simp only [driveDiff,ite_eq_left ha,inputDiff_slow,Pi.single_eq_of_ne hk.symm,mul_zero,
        zero_add,offL,ite_eq_right hk]
      exact gate_mul_le (hL a k) (phi'_abs hs.1 _) le_rfl
    · simp only [driveDiff,ite_eq_right ha,abs_zero]
      exact mul_nonneg (hL a k) (abs_nonneg _)
  · apply ContinuousLinearMap.opNorm_le_bound _ (hP a i)
    intro v
    rw [norm_one,h.fz hs.1 hf]
    by_cases ha : a ∈ I
    · simp only [driveDiff,ite_eq_left ha,inputDiff_fast,Pi.zero_apply,mul_zero,zero_add]
      exact gate_mul_le (hP a i) (sat'_abs hs.1 _) (PiLp.norm_apply_le v j)
    · simp only [driveDiff,ite_eq_right ha,abs_zero]
      exact mul_nonneg (hP a i) (norm_nonneg _)

end Example

end DirectedFastSlow

end
