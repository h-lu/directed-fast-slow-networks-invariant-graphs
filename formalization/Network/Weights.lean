module

public import Network.Components

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Rate tests and component weights extended by zero to the original network. -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}

theorem Metzler.diag_le [Nonempty ι] (h : Metzler M) (i : ι) : M i i ≤ sa M := by
  refine h.pf.2 (v := Pi.single i 1) ?_ ?_ ?_
  · intro j
    by_cases hi : j = i <;> simp [hi]
  · intro he
    have := congrFun he i
    simp at this
  · rw [mulVec_single_one]
    intro j
    by_cases hij : j = i
    · subst j
      simp
    · simpa [Pi.single_eq_of_ne hij] using h j i hij

omit [DecidableEq ι] in
theorem Metzler.principal_le (h : Metzler M) {x : ι → ℝ} (hx : 0 ≤ x) (s : Set ι)
    (i : s) :
    (M.submatrix (fun j : s => j.val) (fun j : s => j.val) *ᵥ (fun j => x j.val)) i ≤
      (M *ᵥ x) i.val := by
  let g := fun j => M i.val j * x j
  change ∑ j : s, g j.val ≤ ∑ j, g j
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ s) g]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => ?_)
  exact mul_nonneg (h _ _ (fun he => j.property (he ▸ i.property))) (hx _)

theorem Metzler.shift_sa [Nonempty ι] (h : Metzler M) (t : ℝ) :
    sa (M + t • 1) = sa M + t := by
  have h' : Metzler (M + t • 1) := by
    intro i j hij
    simpa [hij] using h i j hij
  apply le_antisymm
  · obtain ⟨x,hx,hne,he⟩ := h'.pf.1
    rw [add_mulVec, smul_mulVec, one_mulVec] at he
    rw [← sub_le_iff_le_add]
    apply h.pf.2 hx hne
    rw [sub_smul, ← he, add_sub_cancel_right]
  · obtain ⟨x,hx,hne,he⟩ := h.pf.1
    apply h'.pf.2 hx hne
    rw [add_smul, add_mulVec, smul_mulVec, one_mulVec, he]

/-- Extend a column on a subtype to a column on the original index set. -/
def extendZero {s : Set ι} (x : s → ℝ) : ι → ℝ := fun i => if hi : i ∈ s then x ⟨i,hi⟩ else 0

omit [Fintype ι] [DecidableEq ι] in
theorem extendZero_mem {s : Set ι} (x : s → ℝ) {i : ι} (hi : i ∈ s) :
    extendZero x i = x ⟨i,hi⟩ := dite_eq_left hi

omit [Fintype ι] [DecidableEq ι] in
theorem extendZero_out {s : Set ι} (x : s → ℝ) {i : ι} (hi : i ∉ s) :
    extendZero x i = 0 := dite_eq_right hi

omit [DecidableEq ι] in
theorem extendZero_mulVec {s : Set ι} (x : s → ℝ) (i : s) :
    (M *ᵥ extendZero x) i =
      (M.submatrix (fun j : s => j.val) (fun j : s => j.val) *ᵥ x) i := by
  rw [mulVec, dotProduct, ← Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ s)]
  have hz : ∑ j : {j // j ∉ s}, M i j.val * extendZero x j.val = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [extendZero_out x j.property, mul_zero]
  rw [hz, add_zero]
  exact Finset.sum_congr rfl fun j _ => by rw [extendZero_mem x j.property]; rfl

omit [DecidableEq ι] in
theorem extendZero_vecMul {s : Set ι} (x : s → ℝ) (i : s) :
    (extendZero x ᵥ* M) i =
      (x ᵥ* M.submatrix (fun j : s => j.val) (fun j : s => j.val)) i := by
  rw [← mulVec_transpose, ← mulVec_transpose, extendZero_mulVec]
  rfl

namespace Bounds

variable {p m : ℕ} {b : Bounds p m} {v : Vertex p m} {y : ℝ}

theorem Valid.pencil_metzler (hb : b.Valid) (y : ℝ) : Metzler (b.pencil y) := by
  intro i j hij
  simpa [pencil, hij] using hb.nonneg i j

theorem W_slow (hn : ¬ b.HasFast v) (y : ℝ) : b.W v y = b.W v 0 + (-y) • 1 := by
  ext i j
  by_cases he : i = j
  · subst j
    rw [W_diag, Matrix.add_apply, W_diag]
    rcases i with ⟨a|k,ha⟩
    · simp [sub_eq_add_neg]
    · exact (hn ⟨k,ha⟩).elim
  · simp [he, W_off _ _ _ he]

theorem W_fast (hn : ¬ b.HasSlow v) (y : ℝ) : b.W v y = b.W v 0 + y • 1 := by
  ext i j
  by_cases he : i = j
  · subst j
    rw [W_diag, Matrix.add_apply, W_diag]
    rcases i with ⟨a|k,ha⟩
    · exact (hn ⟨a,ha⟩).elim
    · simp
      ring
  · simp [he, W_off _ _ _ he]

theorem Valid.W_slow_nonneg (hb : b.Valid) (hn : ¬ b.HasFast v) :
    Nonneg (b.W v 0) := by
  intro i j
  by_cases he : i = j
  · subst j
    rw [W_diag]
    rcases i with ⟨a|k,ha⟩
    · simpa using hb.nonneg (.inl a) (.inl a)
    · exact (hn ⟨k,ha⟩).elim
  · exact hb.W_metzler _ _ _ _ he

theorem Valid.W_fast_stable [NeZero m] (hb : b.Valid) (hn : ¬ b.HasSlow v) :
    sa (b.W v 0) < 0 := by
  obtain ⟨x,hx,hs⟩ := hb.1.metzler.strict_weight hb.1.stable
  let z : Vertex p m → ℝ := Sum.elim 0 x
  have hz : 0 ≤ z := by
    rintro (a|i)
    · exact le_rfl
    · exact (hx i).le
  refine (hb.W_metzler v 0).sa_lt (x := fun j => z j) ?_ ?_
  · rintro ⟨a|i,h⟩
    · exact (hn ⟨a,h⟩).elim
    · exact hx i
  · intro i
    rw [W_pencil, zero_mul]
    refine ((hb.pencil_metzler 0).principal_le hz (b.scc v) i).trans_lt ?_
    rcases i with ⟨a|i,h⟩
    · exact (hn ⟨a,h⟩).elim
    · rw [pencil_eq, zero_smul, zero_smul, add_zero, fromBlocks_mulVec]
      change (b.V *ᵥ (0 : Fin p → ℝ)) i + ((-b.loss.D) *ᵥ x) i < 0
      simpa using hs i

theorem Valid.rate_iff (hb : b.Valid) :
    y ∈ b.rates v ↔ sa (b.W v y) ≤ 0 ∧ (¬ b.HasSlow v → 0 ≤ y) := by
  by_cases h : b.Mixed v
  · simp [rates, h, h.1]
  by_cases hs : b.HasSlow v
  · have hn : ¬b.HasFast v := fun hf => h ⟨hs,hf⟩
    rw [rates, ite_eq_right h, ite_eq_left hs, (hb.W_slow_nonneg hn).rho_eq_sa, W_slow hn y,
      (hb.W_metzler _ 0).shift_sa]
    simp [hs, ← sub_eq_add_neg]
  · rw [rates, ite_eq_right h, ite_eq_right hs, W_fast hs y, (hb.W_metzler _ 0).shift_sa]
    simp only [mem_Icc, hs, not_false_eq_true, true_implies]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

theorem Valid.slow_lt_rate (hb : b.Valid) (hy : sa (b.W v y) ≤ 0)
    (hs : b.HasSlow v) : 0 < y := by
  obtain ⟨a,ha⟩ := hs
  have h := ((hb.W_metzler v y).diag_le ⟨.inl a, ha⟩).trans hy
  rw [W_diag] at h
  change b.A a a + (-1 * y - 0) ≤ 0 at h
  linarith [hb.2.2.1 a]

theorem Valid.positive_rate [NeZero m] (hb : b.Valid) (hp : b.Passes) (v) :
    ∃ y : ℝ, 0 < y ∧ sa (b.W v y) ≤ 0 := by
  by_cases hs : b.HasSlow v
  · have hn : (b.rates v).Nonempty := by
      by_cases hm : b.Mixed v
      · exact hp v hm
      · simp [rates, hm, hs]
    obtain ⟨y,hy⟩ := hn
    have hl := (hb.rate_iff.mp hy).1
    exact ⟨y,hb.slow_lt_rate hl hs,hl⟩
  · refine ⟨-sa (b.W v 0), neg_pos.mpr (hb.W_fast_stable hs), ?_⟩
    rw [W_fast hs, (hb.W_metzler _ _).shift_sa, add_neg_cancel]

end Bounds

end DirectedFastSlow

end
