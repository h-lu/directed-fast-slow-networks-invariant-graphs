module

public import Network.LinearFlow

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Positive comparison for the exact matrix exponential, including
the case of zero initial errors in some or all coordinates. -/

namespace Metzler

variable {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
  {x : Fin m → ℝ} {δ k s : ℝ}

def upper (M : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) (δ k t : ℝ) :=
  linearFlow M x t + (δ * Real.exp (k*t)) • (1 : Fin m → ℝ)

def speed (M : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) (δ k t : ℝ) :=
  M *ᵥ linearFlow M x t + (k * (δ * Real.exp (k*t))) • (1 : Fin m → ℝ)

theorem upper_deriv (M : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) (δ k t : ℝ) (i) :
    HasDerivAt (fun u => upper M x δ k u i) (speed M x δ k t i) t := by
  simp only [upper,speed,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one]
  have h : HasDerivAt (fun u => δ * Real.exp (k*u)) (k * (δ * Real.exp (k*t))) t := by
    convert (((hasDerivAt_id' t).const_mul k).exp.const_mul δ) using 1
    ring
  exact (linearFlow_component M x t i).fun_add h

theorem strict_speed (hk : ∀ i, (M *ᵥ 1) i < k) (hδ : 0 < δ) (t) (i) :
    (M *ᵥ upper M x δ k t) i < speed M x δ k t i := by
  simp only [upper,speed,mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Pi.one_apply,mul_one]
  rw [mul_comm k (δ * _)]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (hk i) (mul_pos hδ (Real.exp_pos _))) _

theorem exists_k (M : Matrix (Fin m) (Fin m) ℝ) : ∃ k : ℝ, ∀ i, (M *ᵥ 1) i < k := by
  obtain ⟨r,hr⟩ := (Set.finite_range (M *ᵥ 1)).bddAbove
  exact ⟨r+1,fun i => (hr (mem_range_self _)).trans_lt (lt_add_one _)⟩

theorem upper_tendsto (M : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) (k t : ℝ) :
    Tendsto (fun δ => upper M x δ k t) (𝓝[>] 0) (𝓝 (linearFlow M x t)) := by
  have hc : Continuous (fun δ => upper M x δ k t) := by unfold upper; fun_prop
  simpa [upper] using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto

theorem linearFlow_nn (hm : Metzler M) (hx : 0 ≤ x) (hs : 0 ≤ s) : 0 ≤ linearFlow M x s := by
  obtain ⟨k,hk⟩ := exists_k M
  refine ge_of_tendsto (upper_tendsto M x k s) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  change 0 < δ at hδ
  let Y := upper M x δ k
  have h₀ : -Y 0 ≤ 0 := by
    rw [neg_nonpos]
    exact add_nonneg (by rw [linearFlow_zero]; exact hx)
      (smul_nonneg (mul_pos hδ (Real.exp_pos _)).le zero_le_one)
  have hc (t : ℝ) (_ : t ∈ Icc 0 s) (ht : -Y t ≤ 0)
      (i) (he : (-Y t) i = 0) : -speed M x δ k t i < 0 := by
    have hle := hm.row_mono (neg_nonpos.mp ht) (i := i)
      (by simpa using (neg_eq_zero.mp (show -(Y t i) = 0 from he)).symm)
    rw [mulVec_zero,Pi.zero_apply] at hle
    exact neg_neg_of_pos (hle.trans_lt (strict_speed hk hδ t i))
  exact neg_nonpos.mp (vector_barrier (g := fun t => -Y t)
    (g' := fun t => -speed M x δ k t)
    (fun t _ i => (upper_deriv M x δ k t i).neg) h₀ hc s (right_mem_Icc.mpr hs))

theorem norm_comparison (hm : Metzler M) {X d : ℝ → Fin m → ℝ} (hs : 0 ≤ s)
    (hn : ∀ t ∈ Icc 0 s, 0 ≤ X t)
    (hd : ∀ t ∈ Icc 0 s, ∀ i, HasDerivAt (fun r => X r i ^ 2) (d t i) t)
    (hb : ∀ t ∈ Icc 0 s, ∀ i, d t i ≤ 2 * X t i * (M *ᵥ X t) i) :
    X s ≤ linearFlow M (X 0) s := by
  obtain ⟨k,hk⟩ := exists_k M
  refine ge_of_tendsto (upper_tendsto M (X 0) k s) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  change 0 < δ at hδ
  let Y := upper M (X 0) δ k
  let dY := speed M (X 0) δ k
  let g := fun t i => X t i ^ 2 - Y t i ^ 2
  let g' := fun t i => d t i - 2 * Y t i * dY t i
  have h₀ := hn 0 (left_mem_Icc.mpr hs)
  have hY (t) (ht : 0 ≤ t) (i) : 0 < Y t i := by
    simp only [Y,upper,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one]
    exact add_pos_of_nonneg_of_pos (hm.linearFlow_nn h₀ ht i) (mul_pos hδ (Real.exp_pos _))
  have hder (t) (ht : t ∈ Icc 0 s) (i) : HasDerivAt (fun r => g r i) (g' t i) t := by
    have he : HasDerivAt (fun r => Y r i ^ 2) (2 * Y t i * dY t i) t := by
      simpa [Pi.pow_def,Y,dY] using (upper_deriv M (X 0) δ k t i).pow 2
    exact (hd t ht i).fun_sub he
  have hinit : g 0 ≤ 0 := by
    intro i
    refine sub_nonpos.mpr (pow_le_pow_left₀ (h₀ i) ?_ 2)
    simp [Y,upper,hδ.le]
  have cmp (t) (ht : 0 ≤ t) (hg : g t ≤ 0) : X t ≤ Y t :=
    fun i => le_of_sq_le_sq (sub_nonpos.mp (hg i)) (hY t ht i).le
  have hc (t) (ht : t ∈ Icc 0 s) (hg : g t ≤ 0) (i) (he : g t i = 0) : g' t i < 0 := by
    have hxy := cmp t ht.1 hg
    have heq : X t i = Y t i := (hxy i).antisymm
      (le_of_sq_le_sq (sub_eq_zero.mp he).ge (hn t ht i))
    have hlt : (M *ᵥ X t) i < dY t i :=
      (hm.row_mono hxy (i := i) heq).trans_lt (strict_speed hk hδ t i)
    have h := hb t ht i
    rw [heq] at h
    exact sub_neg.mpr (h.trans_lt (mul_lt_mul_of_pos_left hlt (mul_pos two_pos (hY t ht.1 i))))
  exact cmp s hs (vector_barrier hder hinit hc s (right_mem_Icc.mpr hs))

end Metzler

end DirectedFastSlow

end
