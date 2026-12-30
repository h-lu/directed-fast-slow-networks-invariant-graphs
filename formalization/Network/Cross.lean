module

public import Network.RateOrder

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Pairing the update against a column on the first component and a row
on the last. There are two endpoint contributions and a remainder. -/

namespace Bounds

variable {p m : ℕ} {b : Bounds p m} {v w : Vertex p m} {x z : Vertex p m → ℝ}
  {S : Matrix (Fin m) (Fin p) ℝ}

theorem Before.disjoint (h : b.Before v w) {i} (hi : i ∈ b.scc v) : i ∉ b.scc w :=
  fun hj => h.2 (hj.1.trans hi.2)

def cutT (b : Bounds p m) (v : Vertex p m) (S : Matrix (Fin m) (Fin p) ℝ)
    (x : Fin p → ℝ) (a : Fin p) :=
  if Sum.inl a ∈ b.scc v then (b.T S *ᵥ x) a else 0

def cutQ (b : Bounds p m) (w : Vertex p m) (S : Matrix (Fin m) (Fin p) ℝ)
    (z : Fin m → ℝ) (i : Fin m) :=
  if Sum.inr i ∈ b.scc w then (z ᵥ* b.Q S) i else 0

def cross (b : Bounds p m) (v w : Vertex p m) (S : Matrix (Fin m) (Fin p) ℝ)
    (z : Fin m → ℝ) (x : Fin p → ℝ) (i j : Vertex p m) :=
  if i ∉ b.scc v ∧ j ∉ b.scc w then row S z i * b.K i j * col S x j else 0

theorem split_K (hb : b.Valid) (h : b.Before v w) (X Y : Vertex p m → ℝ) :
    Y ⬝ᵥ b.K *ᵥ X =
    (∑ i, if i ∈ b.scc v then Y i * (b.K *ᵥ X) i else 0) +
    (∑ j, if j ∈ b.scc w then (Y ᵥ* b.K) j * X j else 0) +
    ∑ i, ∑ j, if i ∉ b.scc v ∧ j ∉ b.scc w then Y i * b.K i j * X j else 0 := by
  have he (i) : (if i ∈ b.scc v then Y i * (b.K *ᵥ X) i else 0) =
      ∑ j, if i ∈ b.scc v then Y i * b.K i j * X j else 0 := by
    by_cases hi : i ∈ b.scc v <;> simp [hi,mulVec,dotProduct,mul_add,Finset.mul_sum,mul_assoc]
  have hf (j) : (if j ∈ b.scc w then (Y ᵥ* b.K) j * X j else 0) =
      ∑ i, if j ∈ b.scc w then Y i * b.K i j * X j else 0 := by
    by_cases hj : j ∈ b.scc w <;> simp [hj,vecMul,dotProduct,add_mul,Finset.sum_mul]
  simp_rw [he,hf]
  rw [Finset.sum_comm (f := fun j i => if j ∈ b.scc w then Y i * b.K i j * X j else 0),
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mulVec,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : i ∈ b.scc v
  · by_cases hj : j ∈ b.scc w
    · have hz : b.K i j = 0 :=
        not_ne_iff.mp fun he => h.2 ((hj.1.trans (hb.follows_K he)).trans hi.2)
      simp [hz]
    · simp [hi,hj,mul_assoc]
  · by_cases hj : j ∈ b.scc w <;> simp [hi,hj,mul_assoc]

theorem cross_eq (hb : b.Valid) (h : b.Before v w) (hx : b.Supported v x)
    (hz : b.Supported w z) (S : Matrix (Fin m) (Fin p) ℝ) :
    b.cap * (fa z ⬝ᵥ b.step S *ᵥ sl x) =
      (fa z ᵥ* S) ⬝ᵥ b.cutT v S (sl x) +
      b.cutQ w S (fa z) ⬝ᵥ S *ᵥ sl x +
      ∑ i, ∑ j, b.cross v w S (fa z) (sl x) i j := by
  rw [← K_pair,split_K hb h]
  congr 1
  congr 1
  · rw [Fintype.sum_sum_type]
    have he (i : Fin m) : (if Sum.inr i ∈ b.scc v then
        row S (fa z) (.inr i) * (b.K *ᵥ col S (sl x)) (.inr i) else 0) = 0 := by
      split
      · rename_i hi
        rw [show row S (fa z) (.inr i) = 0 from hz.off _ (h.disjoint hi),zero_mul]
      · rfl
    simp only [he,Finset.sum_const_zero,add_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [cutT,K_slow]
    split <;> simp [row]
  · rw [Fintype.sum_sum_type]
    have he (a : Fin p) : (if Sum.inl a ∈ b.scc w then
        (row S (fa z) ᵥ* b.K) (.inl a) * col S (sl x) (.inl a) else 0) = 0 := by
      split
      · rename_i ha
        rw [show col S (sl x) (.inl a) = 0 from hx.off _ (fun hv => h.disjoint hv ha),mul_zero]
      · rfl
    simp only [he,Finset.sum_const_zero,zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cutQ,K_fast]
    split <;> simp [col]

theorem cross_bound (hb : b.Valid) (h : b.Before v w)
    {y r : ℝ} (hy : 0 ≤ y) (hr : r ≤ b.cap) (hx : b.RightBound v y x)
    (hz : b.LeftBound w r z) (n : ℕ) :
    b.cap * (fa z ⬝ᵥ b.iter (n+1) *ᵥ sl x) ≤
      (b.cap-(r-y)) * (fa z ⬝ᵥ b.iter n *ᵥ sl x) +
      ∑ i, ∑ j, b.cross v w (b.iter n) (fa z) (sl x) i j := by
  rw [iter, cross_eq hb h hx.toSupported hz.toSupported]
  apply add_le_add_left
  have h₁ : b.cutT v (b.iter n) (sl x) ≤ y • sl x := by
    intro a
    rw [cutT]
    split
    · exact hx.T_le hb (hb.causal_iter n) (hx.iter hb hy n) a ‹_›
    · exact mul_nonneg hy (hx.sl_nn a)
  have h₂ : b.cutQ w (b.iter n) (fa z) ≤ (b.cap-r) • fa z := by
    intro i
    rw [cutQ]
    split
    · exact hz.Q_le hb (hb.causal_iter n) (hz.iter hb hr n) i ‹_›
    · exact mul_nonneg (sub_nonneg.mpr hr) (hz.fa_nn i)
  have hu : (fa z ᵥ* b.iter n) ⬝ᵥ b.cutT v (b.iter n) (sl x) ≤
      (fa z ᵥ* b.iter n) ⬝ᵥ (y • sl x) :=
    Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (h₁ a) ((hb.iter_nn n).vec hz.fa_nn a)
  have hv : b.cutQ w (b.iter n) (fa z) ⬝ᵥ b.iter n *ᵥ sl x ≤
      ((b.cap-r) • fa z) ⬝ᵥ b.iter n *ᵥ sl x :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (h₂ i) (mulVec_nonneg (hb.iter_nn n) hx.sl_nn i)
  refine (add_le_add hu hv).trans_eq ?_
  rw [dotProduct_smul,← dotProduct_mulVec,smul_dotProduct,smul_eq_mul,smul_eq_mul]
  ring

theorem cross_identity (hb : b.Valid) (h : b.Before v w) (hx : b.Supported v x)
    (hz : b.Supported w z) (hs : b.Riccati S)
    {y r : ℝ} (hT : b.cutT v S (sl x) = y • sl x)
    (hQ : b.cutQ w S (fa z) = (b.cap-r) • fa z) :
    (r-y) * (fa z ⬝ᵥ S *ᵥ sl x) = ∑ i, ∑ j, b.cross v w S (fa z) (sl x) i j := by
  have he := cross_eq hb h hx hz S
  rw [hs.fixed,hT,hQ,dotProduct_smul,← dotProduct_mulVec,smul_dotProduct,
    smul_eq_mul,smul_eq_mul] at he
  linarith only [he]

end Bounds

end DirectedFastSlow

end
