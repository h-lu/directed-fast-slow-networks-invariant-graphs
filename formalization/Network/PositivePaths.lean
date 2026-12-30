module

public import Network.Stability

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! A nonnegative Riccati solution is positive on every slow-to-fast
path. A directed passage between distinct components therefore makes
a strictly positive contribution to the cross identity. -/

namespace Bounds

variable {p m : ℕ} {b : Bounds p m} {v w : Vertex p m} {x z : Vertex p m → ℝ}
  {S : Matrix (Fin m) (Fin p) ℝ}

theorem Riccati.positive (hs : b.Riccati S) (hb : b.Valid)
    {a : Fin p} {i : Fin m} (h : b.Reaches (.inl a) (.inr i)) : 0 < S i a := by
  have h₀ (k c) :
      b.V k c + (b.base * S) k c + (S * b.T S) k c = b.cap * S k c :=
    congrArg (fun M => M k c) (raw_fixed.mpr hs.2)
  have h₁ (k c) : b.V k c ≤ b.cap * S k c := by
    rw [← h₀]
    exact (le_add_of_nonneg_right ((hb.base_nn.mul hs.1) k c)).trans
      (le_add_of_nonneg_right ((hs.1.mul (hb.T_nn hs.1)) k c))
  have h₂ (k c j) : b.base k j * S j c ≤ b.cap * S k c := by
    rw [← h₀]
    have h' : b.base k j * S j c ≤ (b.base * S) k c :=
      Finset.single_le_sum (f := fun l => b.base k l * S l c)
        (fun l _ => mul_nonneg (hb.base_nn k l) (hs.1 l c)) (Finset.mem_univ j)
    linarith only [h', hb.2.2.2.2 k c,(hs.1.mul (hb.T_nn hs.1)) k c]
  have h₃ (k c l) : S k l * b.T S l c ≤ b.cap * S k c := by
    rw [← h₀]
    have h' : S k l * b.T S l c ≤ (S * b.T S) k c :=
      Finset.single_le_sum (f := fun j => S k j * b.T S j c)
        (fun j _ => mul_nonneg (hs.1 k j) (hb.T_nn hs.1 j c)) (Finset.mem_univ l)
    linarith only [h',hb.2.2.2.2 k c,hb.base_nn.mul hs.1 k c]
  let P := Sum.elim (fun c => ∀ k, 0 < S k c → 0 < S k a) (fun j => 0 < S j a)
  refine reaches_closed (b := b) (v := .inl a) (w := .inr i) (P := P) (fun _ h => h) ?_ h
  rintro (c|j) (l|k) h' he
  · intro k hk
    apply h' k
    have hT : 0 < b.T S l c :=
      add_pos_of_pos_of_nonneg he (Nonneg.mul hb.2.2.2.1 hs.1 l c)
    exact pos_of_mul_pos_right ((mul_pos hk hT).trans_le (h₃ k c l)) b.cap_pos.le
  · exact h' k (pos_of_mul_pos_right
      (lt_of_lt_of_le (show 0 < b.V k c from he) (h₁ k c)) b.cap_pos.le)
  · intro k hk
    have hU : 0 < (b.U * S) l a :=
      Finset.sum_pos' (f := fun i => b.U l i * S i a)
        (fun i _ => mul_nonneg (hb.2.2.2.1 l i) (hs.1 i a))
        ⟨j,Finset.mem_univ _,mul_pos he h'⟩
    have hT : 0 < b.T S l a := add_pos_of_nonneg_of_pos (hb.2.1 l a) hU
    exact pos_of_mul_pos_right ((mul_pos hk hT).trans_le (h₃ k a l)) b.cap_pos.le
  · have hB : 0 < b.base k j := by
      rw [base_eq,Matrix.add_apply]
      apply add_pos_of_pos_of_nonneg (show 0 < b.loss.B k j from he)
      by_cases hkj : k = j
      · subst j
        rw [diagonal_apply_eq]
        exact sub_nonneg.mpr (b.cap_gt k).le
      · simp [hkj]
    exact pos_of_mul_pos_right ((mul_pos hB h').trans_le (h₂ k a j)) b.cap_pos.le

theorem influence_K (b : Bounds p m) (i j) : b.influence i j ≤ b.K i j := by
  rw [K_eq,Matrix.add_apply]
  apply le_add_of_nonneg_right
  by_cases he : i = j
  · subst j
    rw [diagonal_apply_eq]
    cases i with
    | inl => exact le_rfl
    | inr k => exact sub_nonneg.mpr (b.cap_gt k).le
  · simp [he]

theorem col_pos (hs : b.Riccati S) (hb : b.Valid) (hx : b.Supported v x)
    (hv : b.HasSlow v) {j : Fin m} (h : b.Reaches v (.inr j)) :
    0 < col S (sl x) (.inr j) := by
  obtain ⟨a,ha⟩ := hv
  exact Finset.sum_pos' (f := fun k => S j k * sl x k)
    (fun k _ => mul_nonneg (hs.1 _ _) (hx.sl_nn _))
    ⟨a,Finset.mem_univ _,mul_pos (hs.positive hb (ha.2.trans h)) (hx.pos _ ha)⟩

theorem row_pos (hs : b.Riccati S) (hb : b.Valid) (hz : b.Supported w z)
    (hw : b.HasFast w) {a : Fin p} (h : b.Reaches (.inl a) w) :
    0 < row S (fa z) (.inl a) := by
  obtain ⟨i,hi⟩ := hw
  exact Finset.sum_pos' (f := fun k => fa z k * S k a)
    (fun k _ => mul_nonneg (hz.fa_nn _) (hs.1 _ _))
    ⟨i,Finset.mem_univ _,mul_pos (hz.pos _ hi) (hs.positive hb (h.trans hi.1))⟩

theorem cross_pos (hs : b.Riccati S) (hb : b.Valid) (h : b.Before v w)
    (hx : b.Supported v x) (hz : b.Supported w z) (hv : b.HasSlow v) (hw : b.HasFast w) :
    0 < ∑ i, ∑ j, b.cross v w S (fa z) (sl x) i j := by
  have hc (i j) : 0 ≤ b.cross v w S (fa z) (sl x) i j := by
    rw [cross]
    split
    · exact mul_nonneg (mul_nonneg (row_nn hs.1 hz.fa_nn _) (hb.K_nn _ _))
        (col_nn hs.1 hx.sl_nn _)
    · exact le_rfl
  suffices ∃ i j, 0 < b.cross v w S (fa z) (sl x) i j by
    obtain ⟨i,j,hij⟩ := this
    exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hc i j)
      ⟨i,Finset.mem_univ _, Finset.sum_pos' (fun j _ => hc i j) ⟨j,Finset.mem_univ _,hij⟩⟩
  by_contra! hn
  obtain ⟨a,ha⟩ := hv
  obtain ⟨k,hk⟩ := hw
  let P := fun j => b.Reaches j w → b.Reaches v j ∧ j ∉ b.scc w ∧ 0 < col S (sl x) j
  have h0 : P (.inl a) := fun _ => ⟨ha.1,h.disjoint ha,hx.pos _ ha⟩
  have hind (j i) (hj : P j) (hji : 0 < b.influence i j) : P i := by
    intro hi
    obtain ⟨hvj,hjw,hX⟩ := hj ((edge hji).trans hi)
    have hvi := hvj.trans (edge hji)
    have hno (hi' : i ∉ b.scc v) (hY : 0 < row S (fa z) i) : False := by
      have hg := hn i j
      rw [cross,ite_eq_left (show i ∉ b.scc v ∧ j ∉ b.scc w from ⟨hi',hjw⟩)] at hg
      exact (mul_pos (mul_pos hY (hji.trans_le (b.influence_K i j))) hX).not_ge hg
    cases i with
    | inl c =>
      have hcv : Sum.inl c ∈ b.scc v := by
        by_contra hcv
        exact hno hcv (row_pos hs hb hz ⟨k,hk⟩ hi)
      exact ⟨hvi,h.disjoint hcv,hx.pos _ hcv⟩
    | inr l =>
      refine ⟨hvi,?_,col_pos hs hb hx ⟨a,ha⟩ hvi⟩
      intro hl
      exact hno (fun hl' => h.disjoint hl' hl) (hz.pos _ hl)
  exact (reaches_closed h0 hind (ha.2.trans (h.1.trans hk.1)) hk.2).2.1 hk

theorem cross_strict (hs : b.Riccati S) (hb : b.Valid) (h : b.Before v w)
    (hx : b.Supported v x) (hz : b.Supported w z) (hv : b.HasSlow v) (hw : b.HasFast w)
    {y r : ℝ} (hT : b.cutT v S (sl x) = y • sl x)
    (hQ : b.cutQ w S (fa z) = (b.cap-r) • fa z) : y < r := by
  have hp := cross_pos hs hb h hx hz hv hw
  rw [← cross_identity hb h hx hz hs hT hQ] at hp
  apply sub_pos.mp
  exact pos_of_mul_pos_left hp
    (Finset.sum_nonneg fun i _ => mul_nonneg (hz.fa_nn i) (mulVec_nonneg hs.1 hx.sl_nn i))

end Bounds

end DirectedFastSlow

end
