module

public import Network.Support

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Right and left actions of the nonnegative block matrix in Riccati iteration. -/

namespace Bounds

variable {p m : ℕ} {b : Bounds p m} {S : Matrix (Fin m) (Fin p) ℝ}
  {v : Vertex p m} {x : Fin p → ℝ} {z : Fin m → ℝ} {w : Vertex p m → ℝ}

abbrev sl (w : Vertex p m → ℝ) := fun a => w (.inl a)
abbrev fa (w : Vertex p m → ℝ) := fun i => w (.inr i)

def col (S : Matrix (Fin m) (Fin p) ℝ) (x : Fin p → ℝ) : Vertex p m → ℝ :=
  Sum.elim x (S *ᵥ x)
def row (S : Matrix (Fin m) (Fin p) ℝ) (z : Fin m → ℝ) : Vertex p m → ℝ :=
  Sum.elim (z ᵥ* S) z

theorem col_nn (h : Nonneg S) (hx : 0 ≤ x) : 0 ≤ col S x := by
  rintro (a|i)
  · exact hx a
  · exact mulVec_nonneg h hx i

theorem row_nn (h : Nonneg S) (hz : 0 ≤ z) : 0 ≤ row S z := by
  rintro (a|i)
  · exact h.vec hz a
  · exact hz i

theorem Follows.col {S : Matrix (Fin m) (Fin p) ℝ} (h : b.Causal S)
    (hx : b.Down v Sum.inl x) : b.Down v id (Bounds.col S x) := by
  rintro (a|i) ha
  · exact hx (i := a) ha
  · exact h.down hx (i := i) ha

theorem Follows.row {S : Matrix (Fin m) (Fin p) ℝ} (h : b.Causal S)
    (hz : b.Up v Sum.inr z) : b.Up v id (Bounds.row S z) := by
  rintro (a|i) ha
  · exact h.up hz (i := a) ha
  · exact hz (i := i) ha

theorem Supported.sl_down (h : b.Supported v w) : b.Down v Sum.inl (sl w) :=
  fun _ ha => (h.mem ha).1

theorem Supported.fa_up (h : b.Supported v w) : b.Up v Sum.inr (fa w) :=
  fun _ hi => (h.mem hi).2

theorem Supported.sl_nn (h : b.Supported v w) : 0 ≤ sl w := fun _ => h.nonneg _
theorem Supported.fa_nn (h : b.Supported v w) : 0 ≤ fa w := fun _ => h.nonneg _

theorem K_eq (b : Bounds p m) :
    b.K = b.influence + diagonal (Sum.elim (fun _ => 0) (fun i => b.cap - b.loss.γ i)) := by
  rw [K,base_eq]
  ext (a|i) (c|j)
  · by_cases h : a = c <;> simp [influence,h]
  · simp [influence]
  · simp [influence]
  · by_cases h : i = j <;> simp [influence,h]

theorem K_slow (b : Bounds p m) (S : Matrix (Fin m) (Fin p) ℝ) (x : Fin p → ℝ) (a) :
    (b.K *ᵥ col S x) (.inl a) = (b.T S *ᵥ x) a := by
  rw [K,fromBlocks_mulVec,T,add_mulVec,← mulVec_mulVec]
  rfl

theorem K_fast (b : Bounds p m) (S : Matrix (Fin m) (Fin p) ℝ) (z : Fin m → ℝ) (i) :
    (row S z ᵥ* b.K) (.inr i) = (z ᵥ* b.Q S) i := by
  rw [K,vecMul_fromBlocks,Q,vecMul_add,← vecMul_vecMul,add_comm (z ᵥ* _)]
  rfl

theorem K_col (b : Bounds p m) (S : Matrix (Fin m) (Fin p) ℝ) (x : Fin p → ℝ) (i) :
    (b.K *ᵥ col S x) (.inr i) + (S *ᵥ (b.T S *ᵥ x)) i =
      b.cap * (b.step S *ᵥ x) i := by
  have he := congrArg (fun R => (R *ᵥ x) i) (b.cap_step S)
  simp only [smul_mulVec,Pi.smul_apply,smul_eq_mul,raw,add_mulVec,← mulVec_mulVec] at he
  rw [K,fromBlocks_mulVec,he]
  rfl

theorem K_row (b : Bounds p m) (S : Matrix (Fin m) (Fin p) ℝ) (z : Fin m → ℝ) (a) :
    (row S z ᵥ* b.K) (.inl a) + ((z ᵥ* b.Q S) ᵥ* S) a =
      b.cap * (z ᵥ* b.step S) a := by
  have he := congrArg (fun R => (z ᵥ* R) a) (b.cap_step S)
  simp only [vecMul_smul,Pi.smul_apply,smul_eq_mul,raw_alt,vecMul_add,← vecMul_vecMul] at he
  rw [K,vecMul_fromBlocks,he,add_comm (z ᵥ* b.V)]
  rfl

theorem K_pair (b : Bounds p m) (S : Matrix (Fin m) (Fin p) ℝ)
    (z : Fin m → ℝ) (x : Fin p → ℝ) :
    row S z ⬝ᵥ b.K *ᵥ col S x = b.cap * (z ⬝ᵥ b.step S *ᵥ x) := by
  have he : fa (b.K *ᵥ col S x) + S *ᵥ (b.T S *ᵥ x) = b.cap • (b.step S *ᵥ x) :=
    funext (b.K_col _ _)
  have he' : sl (b.K *ᵥ col S x) = b.T S *ᵥ x := funext (b.K_slow _ _)
  rw [← smul_eq_mul,← dotProduct_smul,← he,dotProduct_add,dotProduct_mulVec z S,← he']
  unfold dotProduct
  rw [Fintype.sum_sum_type,add_comm]
  rfl

end Bounds

end DirectedFastSlow

end
