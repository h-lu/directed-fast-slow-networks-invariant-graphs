module

public import Network.Forward
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Scalar comparison on intervals of varying length. Time in this file runs backwards.
The bound allows growth with elapsed time and decays exponentially in the full length. -/

theorem end_barrier {s : ℝ} {g g' : ℝ → ℝ}
    (hd : ∀ t ∈ Icc 0 s, HasDerivAt g (g' t) t) (he : g s ≤ 0)
    (hp : ∀ t ∈ Icc 0 s, 0 < g t → 0 < g' t) :
    ∀ t ∈ Icc 0 s, g t ≤ 0 := by
  intro t ht
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩
    (show ContinuousOn g (Icc 0 s) from
      fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  refine (hm ht).trans (le_of_not_gt fun h => ?_)
  have hus : u < s := lt_of_le_of_ne hu.2 fun e => h.not_ge (e.symm ▸ he)
  have hdec := decreases_right (hd u hu).neg (neg_neg_of_pos (hp u hu h))
  obtain ⟨a,ha,ha'⟩ := (hdec.and (eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hus)))).exists
  exact (neg_lt_neg_iff.mp ha).not_ge (hm ⟨hu.1.trans (le_of_lt ha'.1),ha'.2⟩)

theorem start_barrier {s : ℝ} {g g' : ℝ → ℝ}
    (hd : ∀ t ∈ Icc 0 s, HasDerivAt g (g' t) t) (he : g 0 ≤ 0)
    (hp : ∀ t ∈ Icc 0 s, g t = 0 → g' t < 0) :
    ∀ t ∈ Icc 0 s, g t ≤ 0 := by
  have hc : ContinuousOn g (Icc 0 s) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hcl : IsClosed ({t | g t ≤ 0} ∩ Icc 0 s) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le hc continuousOn_const
  suffices Icc 0 s ⊆ {t | g t ≤ 0} from fun _ ht => this ht
  apply hcl.Icc_subset_of_forall_mem_nhdsWithin he
  rintro t ⟨ht,ht'⟩
  change ∀ᶠ r in 𝓝[>] t, g r ≤ 0
  have h := hd t (Ico_subset_Icc_self ht')
  rcases (show g t ≤ 0 from ht).eq_or_lt with h0 | hlt
  · exact (decreases_right h (hp t (Ico_subset_Icc_self ht') h0)).mono
      fun _ h' => h'.le.trans_eq h0
  · exact h.continuousAt.continuousWithinAt.tendsto.eventually (ge_mem_nhds hlt)

theorem deriv_exp_bound (C k c s t : ℝ) :
    HasDerivAt (fun r => C * Real.exp (k * r - c * s)) (k * (C * Real.exp (k * t - c * s))) t := by
  convert (((hasDerivAt_id' t).const_mul k).sub_const (c*s)).exp.const_mul C using 1
  ring

variable {α : Type} {L : α → ℝ} {F G : α → ℝ → ℝ}

/-- Uniform exponential upper bound, with constants independent of the segment. -/
def ExpBound (L : α → ℝ) (F : α → ℝ → ℝ) : Prop :=
  ∃ C k c : ℝ, 0 ≤ C ∧ 0 ≤ k ∧ 0 < c ∧
    ∀ i t, t ∈ Icc 0 (L i) → F i t ≤ C * Real.exp (k*t - c*L i)

namespace ExpBound

theorem mono (h : ExpBound L F) (h' : ∀ i t, t ∈ Icc 0 (L i) → G i t ≤ F i t) :
    ExpBound L G := by
  obtain ⟨C,k,c,hC,hk,hc,hb⟩ := h
  exact ⟨C,k,c,hC,hk,hc,fun i t ht => (h' i t ht).trans (hb i t ht)⟩

theorem nonpos (h : ∀ i t, t ∈ Icc 0 (L i) → F i t ≤ 0) : ExpBound L F :=
  ⟨0,0,1,le_rfl,le_rfl,zero_lt_one,fun i t ht => by simpa using h i t ht⟩

theorem base (L : α → ℝ) : ExpBound L (fun i _ => Real.exp (-L i)) := by
  refine ⟨1,0,1,zero_le_one,le_rfl,zero_lt_one,?_⟩
  intro i t _
  simp

theorem mul (h : ExpBound L F) {a : ℝ} (ha : 0 ≤ a) :
    ExpBound L (fun i t => a * F i t) := by
  obtain ⟨C,k,c,hC,hk,hc,hb⟩ := h
  refine ⟨a*C,k,c,mul_nonneg ha hC,hk,hc,fun i t ht => ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb i t ht) ha

theorem add (h : ExpBound L F) (h' : ExpBound L G) :
    ExpBound L (fun i t => F i t + G i t) := by
  obtain ⟨C,k,c,hC,hk,hc,hb⟩ := h
  obtain ⟨D,r,d,hD,hr,hd,he⟩ := h'
  refine ⟨C+D,max k r,min c d,add_nonneg hC hD,le_max_of_le_left hk,
    lt_min hc hd,fun i t ht => ?_⟩
  rw [add_mul]
  have hL := ht.1.trans ht.2
  exact add_le_add ((hb i t ht).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.1)
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hL))) hC))
    ((he i t ht).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.1)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hL))) hD))

theorem sum {ι : Type} {g : ι → α → ℝ → ℝ} (s : Finset ι)
    (h : ∀ j ∈ s, ExpBound L (g j)) :
    ExpBound L (fun i t => ∑ j ∈ s, g j i t) := by
  induction s using Finset.induction_on with
  | empty => exact nonpos (by simp)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end ExpBound

/-- A uniformly bounded quantity with a lower differential inequality can be
estimated from the far end. The proof uses a growing barrier only where it
lies below the uniform bound. -/
theorem ExpBound.from_end {F' : α → ℝ → ℝ} {y M : ℝ} (hy : 0 < y)
    (hbound : ∀ i t, t ∈ Icc 0 (L i) → F i t ≤ M)
    (hd : ∀ i t, t ∈ Icc 0 (L i) → HasDerivAt (F i) (F' i t) t)
    (hineq : ∀ i t, t ∈ Icc 0 (L i) → y * F i t - G i t ≤ F' i t)
    (hG : ExpBound L G) : ExpBound L F := by
  obtain ⟨C,K,c,hC,hK,hc,hg⟩ := hG
  let k := y/2
  have hk : 0 < k := half_pos hy
  let d := min k (c*k/(K+k))
  have hdpos : 0 < d := lt_min hk (div_pos (mul_pos hc hk) (add_pos_of_nonneg_of_pos hK hk))
  have hdk : d ≤ k := min_le_left _ _
  have hdc : d*(K+k) ≤ c*k := (le_div_iff₀ (by linarith : 0 < K+k)).mp (min_le_right _ _)
  let D := max (max M 1) (C/k)
  have hM : M ≤ D := (le_max_left M 1).trans (le_max_left _ _)
  have hD : 0 < D := zero_lt_one.trans_le ((le_max_right M 1).trans (le_max_left _ _))
  have hCD : C ≤ k*D := by
    rw [mul_comm]
    exact (div_le_iff₀ hk).mp (le_max_right _ _)
  refine ⟨D,k,d,hD.le,hk.le,hdpos,fun i t ht => ?_⟩
  have hs := ht.1.trans ht.2
  let P := fun u : ℝ => D * Real.exp (k*u - d*L i)
  have hterminal : F i (L i) - P (L i) ≤ 0 := by
    apply sub_nonpos.mpr
    refine ((hbound i _ (right_mem_Icc.mpr hs)).trans hM).trans ?_
    apply le_mul_of_one_le_right hD.le
    exact Real.one_le_exp_iff.mpr (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hdk hs))
  apply sub_nonpos.mp
  refine end_barrier (g := fun r => F i r - P r) (g' := fun r => F' i r - k * P r)
    (fun r hr => (hd i r hr).sub (deriv_exp_bound _ _ _ _ r)) hterminal ?_ t ht
  intro u hu hu'
  have hpu : P u < F i u := sub_pos.mp hu'
  have hpd := hpu.trans_le ((hbound i u hu).trans hM)
  have he : Real.exp (k*u - d*L i) < 1 :=
    (mul_lt_mul_iff_right₀ hD).mp (by simpa [P] using hpd)
  have he' := sub_neg.mp (Real.exp_lt_one_iff.mp he)
  have harg : K*u - c*L i ≤ k*u - d*L i := by
    apply le_of_mul_le_mul_left _ hk
    linarith only [mul_le_mul_of_nonneg_left he'.le hK,
      mul_le_mul_of_nonneg_right hdc hs,
      mul_nonneg (mul_nonneg hk.le hk.le) hu.1]
  have hforce : G i u ≤ k * P u := by
    apply (hg i u hu).trans
    unfold P
    rw [← mul_assoc]
    exact mul_le_mul hCD (Real.exp_le_exp.mpr harg) (Real.exp_pos _).le (mul_nonneg hk.le hD.le)
  have hy' : y = k+k := by unfold k; ring
  linarith only [hineq i u hu, hforce, mul_lt_mul_of_pos_left hpu hy,
    congrArg (· * P u) hy']

/-- Upper differential inequality with a small initial value. -/
theorem ExpBound.from_start {F' : α → ℝ → ℝ} {a M : ℝ}
    (hstart : ∀ i, F i 0 ≤ M * Real.exp (-L i))
    (hd : ∀ i t, t ∈ Icc 0 (L i) → HasDerivAt (F i) (F' i t) t)
    (hineq : ∀ i t, t ∈ Icc 0 (L i) → F' i t ≤ a * F i t + G i t)
    (hG : ExpBound L G) : ExpBound L F := by
  obtain ⟨C,K,c,hC,hK,hc,hg⟩ := hG
  let k := max K a + 1
  let D := max M C + 1
  let d := min c 1
  have hCD : C < D := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  have hD : 0 < D := hC.trans_lt hCD
  have hKk : K ≤ k := (lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one).le
  have hcoef : a*D+C < k*D := by
    unfold k
    linarith only [mul_le_mul_of_nonneg_right (le_max_right K a) hD.le,hCD]
  refine ⟨D,k,d,hD.le,hK.trans hKk,lt_min hc zero_lt_one,fun i t ht => ?_⟩
  have hs := ht.1.trans ht.2
  let P := fun u : ℝ => D * Real.exp (k*u - d*L i)
  have h0 : F i 0 - P 0 ≤ 0 := by
    apply sub_nonpos.mpr
    apply (hstart i).trans
    apply mul_le_mul (le_trans (le_max_left M C) (le_add_of_nonneg_right zero_le_one)) _
      (Real.exp_pos _).le hD.le
    exact Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right (show d ≤ 1 from min_le_right _ _) hs])
  apply sub_nonpos.mp
  refine start_barrier (g := fun r => F i r - P r) (g' := fun r => F' i r - k * P r)
    (fun r hr => (hd i r hr).sub (deriv_exp_bound _ _ _ _ r)) h0 ?_ t ht
  intro u hu he
  have hf : G i u ≤ C * Real.exp (k*u-d*L i) :=
    (hg i u hu).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (sub_le_sub (mul_le_mul_of_nonneg_right hKk hu.1)
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hs))) hC)
  have h := hineq i u hu
  rw [sub_eq_zero.mp he] at h
  unfold P at h ⊢
  linarith only [h,hf,mul_lt_mul_of_pos_right hcoef (Real.exp_pos (k*u-d*L i))]

end DirectedFastSlow

end
