module

public import Network.Iteration

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Matrix support follows the sender-to-receiver paths. -/

namespace Bounds

variable {p m : ℕ} {b : Bounds p m} {S : Matrix (Fin m) (Fin p) ℝ}
  {ι κ ν : Type} {r : ι → Vertex p m} {s : κ → Vertex p m} {t : ν → Vertex p m}

def Follows (b : Bounds p m) (r : ι → Vertex p m) (s : κ → Vertex p m)
    (A : Matrix ι κ ℝ) : Prop := ∀ ⦃i j⦄, A i j ≠ 0 → b.Reaches (s j) (r i)

abbrev Causal (b : Bounds p m) := b.Follows Sum.inr Sum.inl

theorem Follows.add {A B : Matrix ι κ ℝ} (h : b.Follows r s A) (g : b.Follows r s B) :
    b.Follows r s (A+B) := by
  intro i j hij
  by_cases ha : A i j = 0
  · exact g (by simpa [ha] using hij)
  · exact h ha

theorem Follows.smul {A : Matrix ι κ ℝ} (h : b.Follows r s A) (c : ℝ) :
    b.Follows r s (c • A) := by
  intro i j hij
  apply h
  exact fun he => hij (by simp [he])

theorem Follows.mul [Fintype κ] {A : Matrix ι κ ℝ} {B : Matrix κ ν ℝ}
    (h : b.Follows r s A) (g : b.Follows s t B) : b.Follows r t (A*B) := by
  intro i j hij
  by_contra hn
  apply hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases ha : A i k = 0
  · simp [ha]
  by_cases hb : B k j = 0
  · simp [hb]
  exact False.elim (hn ((g hb).trans (h ha)))

theorem Valid.follows_A (hb : b.Valid) : b.Follows Sum.inl Sum.inl b.A :=
  fun _ _ h => edge (lt_of_le_of_ne (hb.2.1 _ _) (Ne.symm h))

theorem Valid.follows_U (hb : b.Valid) : b.Follows Sum.inl Sum.inr b.U :=
  fun _ _ h => edge (lt_of_le_of_ne (hb.2.2.2.1 _ _) (Ne.symm h))

theorem Valid.follows_V (hb : b.Valid) : b.Causal b.V :=
  fun _ _ h => edge (lt_of_le_of_ne (hb.2.2.2.2 _ _) (Ne.symm h))

theorem Valid.follows_base (hb : b.Valid) : b.Follows Sum.inr Sum.inr b.base := by
  intro i j hij
  by_cases h : i = j
  · subst j; exact Reaches.refl _ _
  rw [base_eq,Matrix.add_apply,diagonal_apply_ne _ h,add_zero] at hij
  exact edge (lt_of_le_of_ne (hb.1.2.1 i j) (Ne.symm hij))

theorem Valid.follows_K (hb : b.Valid) : b.Follows id id b.K := by
  rintro (a|i) (c|j) h
  · exact hb.follows_A (i := a) (j := c) h
  · exact hb.follows_U (i := a) (j := j) h
  · exact hb.follows_V (i := i) (j := c) h
  · exact hb.follows_base (i := i) (j := j) h

theorem Valid.follows_T (hb : b.Valid) (h : b.Causal S) : b.Follows Sum.inl Sum.inl (b.T S) :=
  hb.follows_A.add (hb.follows_U.mul h)

theorem Valid.follows_Q (hb : b.Valid) (h : b.Causal S) : b.Follows Sum.inr Sum.inr (b.Q S) :=
  hb.follows_base.add (h.mul hb.follows_U)

theorem Valid.causal_iter (hb : b.Valid) (n) : b.Causal (b.iter n) := by
  induction n with
  | zero => exact fun _ _ h => False.elim (h rfl)
  | succ n ih =>
    exact ((hb.follows_V.add (hb.follows_base.mul ih)).add (ih.mul (hb.follows_T ih))).smul _

theorem IterBounded.causal (h : b.IterBounded) (hb : b.Valid) : b.Causal b.least := by
  intro i a hia
  by_contra hn
  refine hia (tendsto_nhds_unique (h.entry hb i a) (tendsto_const_nhds.congr' ?_))
  exact Eventually.of_forall fun n => (not_ne_iff.mp fun he => hn (hb.causal_iter n he)).symm

variable {v : Vertex p m}

def Down (b : Bounds p m) (v : Vertex p m) (r : ι → Vertex p m) (x : ι → ℝ) :=
  ∀ ⦃i⦄, x i ≠ 0 → b.Reaches v (r i)

def Up (b : Bounds p m) (v : Vertex p m) (r : ι → Vertex p m) (x : ι → ℝ) :=
  ∀ ⦃i⦄, x i ≠ 0 → b.Reaches (r i) v

theorem Follows.down [Fintype κ] {A : Matrix ι κ ℝ} (h : b.Follows r s A)
    {x : κ → ℝ} (hx : b.Down v s x) : b.Down v r (A *ᵥ x) := by
  intro i hi
  by_contra hn
  apply hi
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases ha : A i j = 0
  · simp [ha]
  have hz : x j = 0 := not_ne_iff.mp fun hj => hn ((hx hj).trans (h ha))
  simp [hz]

theorem Follows.up [Fintype ι] {A : Matrix ι κ ℝ} (h : b.Follows r s A)
    {x : ι → ℝ} (hx : b.Up v r x) : b.Up v s (x ᵥ* A) := by
  intro j hj
  by_contra hn
  apply hj
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases ha : A i j = 0
  · simp [ha]
  have hz : x i = 0 := not_ne_iff.mp fun hi => hn ((h ha).trans (hx hi))
  simp [hz]

theorem Follows.right_le [Fintype κ] {A : Matrix ι κ ℝ} (h : b.Follows r s A) (ha : Nonneg A)
    {x y : κ → ℝ} (hx : b.Down v s x) (hy : 0 ≤ y)
    (hle : ∀ j, s j ∈ b.scc v → x j ≤ y j) {i} (hi : r i ∈ b.scc v) :
    (A *ᵥ x) i ≤ (A *ᵥ y) i := by
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases he : A i j = 0
  · simp [he]
  apply mul_le_mul_of_nonneg_left _ (ha _ _)
  by_cases hz : x j = 0
  · exact hz.le.trans (hy j)
  exact hle _ ⟨hx hz,(h he).trans hi.2⟩

theorem Follows.left_le [Fintype ι] {A : Matrix ι κ ℝ} (h : b.Follows r s A) (ha : Nonneg A)
    {x y : ι → ℝ} (hx : b.Up v r x) (hy : 0 ≤ y)
    (hle : ∀ i, r i ∈ b.scc v → x i ≤ y i) {j} (hj : s j ∈ b.scc v) :
    (x ᵥ* A) j ≤ (y ᵥ* A) j := by
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases he : A i j = 0
  · simp [he]
  apply mul_le_mul_of_nonneg_right _ (ha _ _)
  by_cases hz : x i = 0
  · exact hz.le.trans (hy i)
  exact hle _ ⟨hj.1.trans (h he),hx hz⟩

end Bounds

end DirectedFastSlow

end
