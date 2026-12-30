module

public import Network.ScalarSign

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Zeros at a limiting equilibrium propagate against every allowed edge
inside the failed component. -/

namespace Example

variable {p m : ℕ} {b : Bounds p m} {v : Vertex p m} {d : Data p m}
  {κ σ ζ : ℝ} {x : Fin p → ℝ} {Y : Fin m → ℝ}

def active (b : Bounds p m) (v : Vertex p m) : Set (Fin p) :=
  {a | Sum.inl a ∈ b.scc v}

theorem mixed_edge (h : b.Mixed v) :
    ∃ i, Sum.inr i ∈ b.scc v ∧ ∃ a ∈ active b v, 0 < b.V i a := by
  obtain ⟨⟨a,ha⟩,⟨i,hi⟩⟩ := h
  by_contra! ht
  let P := fun j : b.scc v => ∃ a, j.val = Sum.inl a
  have h₁ : P ⟨.inl a,ha⟩ := ⟨a,rfl⟩
  have h₂ : P ⟨.inr i,hi⟩ := by
    apply Bounds.along_scc h₁
    rintro ⟨_,ha'⟩ ⟨j,hj⟩ ⟨c,hc⟩ hM
    dsimp at hc
    subst_vars
    cases j with
    | inl k => exact ⟨k,rfl⟩
    | inr k => exact False.elim ((ht k hj c ha').not_gt hM)
  obtain ⟨k,hk⟩ := h₂
  cases hk

theorem slow_at_zero (hd : d.Valid) (hs : 0 < σ) (hx : Sector x) (hY : 0 ≤ Y)
    {a : Fin p} (he : x a = 0) (h : input d σ x Y a = 0)
    (j : Vertex p m) (hM : 0 < d.bounds.influence (.inl a) j) :
    Sum.elim x Y j = 0 := by
  have hL (c) : 0 ≤ offL d a c * phi σ (x c) :=
    mul_nonneg (offL_nn hd a c) (phi_nonneg hs (hx c).1 (hx c).2)
  have hP (i) : 0 ≤ d.P a i * sat σ (Y i) :=
    mul_nonneg (hd.2.2.2.2.2.1 a i) (sat_nonneg hs (hY i))
  cases j with
  | inl c =>
    by_cases hc : c = a
    · exact hc.symm ▸ he
    have hA : 0 < offL d a c := by
      rw [offL,ite_eq_right hc]
      exact pos_of_mul_pos_right (show 0 < d.ε * d.L a c from hM) hd.2.1.le
    rcases (hx c).1.eq_or_lt with h0|hpos
    · exact h0.symm
    have h' : 0 < input d σ x Y a :=
      add_pos_of_pos_of_nonneg ((mul_pos hA (phi_pos hs hpos (hx c).2)).trans_le
        (Finset.single_le_sum (fun k _ => hL k) (Finset.mem_univ c)))
          (Finset.sum_nonneg fun i _ => hP i)
    exact False.elim (h'.ne' h)
  | inr i =>
    have hU : 0 < d.P a i :=
      pos_of_mul_pos_right (show 0 < d.ε * d.P a i from hM) hd.2.1.le
    rcases (show 0 ≤ Y i from hY i).eq_or_lt with h0|hpos
    · exact h0.symm
    have h' : 0 < input d σ x Y a :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ => hL k)
        ((mul_pos hU (sat_pos hs hpos)).trans_le
        (Finset.single_le_sum (fun j _ => hP j) (Finset.mem_univ i)))
    exact False.elim (h'.ne' h)

variable [NeZero m]

theorem fast_at_zero (hd : d.Valid) (hs : ScalarSize d κ σ) (hx : Sector x) (hY : 0 ≤ Y)
    {i : Fin m} (he : Y i = 0) (h : response d κ σ ζ x Y i = 0)
    (j : Vertex p m) (hM : 0 < d.bounds.influence (.inr i) j) :
    Sum.elim x Y j = 0 := by
  have hl := response_lower hd hs x hY ζ i
  rw [he,h,mul_zero,add_zero] at hl
  cases j with
  | inl c =>
    rcases (hx c).1.eq_or_lt with h0|hpos
    · exact h0.symm
    exact False.elim ((add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hs.klt.le) (mulVec_nonneg hd.1.2.1 hY i))
        (source_pos hd hs hx (show 0 < d.bounds.V i c from hM) hpos)).not_ge hl)
  | inr k =>
    rcases (show 0 ≤ Y k from hY k).eq_or_lt with h0|hpos
    · exact h0.symm
    have hB : 0 < (d.loss.B *ᵥ Y) i :=
      (mul_pos (show 0 < d.loss.B i k from hM) hpos).trans_le
        (Finset.single_le_sum (fun j _ => mul_nonneg (hd.1.2.1 i j) (show 0 ≤ Y j from hY j))
          (Finset.mem_univ k))
    exact False.elim ((add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hs.klt) hB)
      (source_nn hd hs hx i)).not_ge hl)

theorem rest_zero (hd : d.Valid) (hs : ScalarSize d κ σ) (hx : Sector x) (hY : 0 ≤ Y)
    (hslow : ∀ a, drive d σ (active d.bounds v) x Y a = 0)
    (hfast : ∀ i, response d κ σ ζ x Y i = 0)
    (hv : ∃ a ∈ active d.bounds v, x a = 0)
    (hout : ∀ a ∉ active d.bounds v, x a = 0) :
    x = 0 ∧ Y = 0 := by
  obtain ⟨a,ha,h0⟩ := hv
  let P := fun j : d.bounds.scc v => Sum.elim x Y j.val = 0
  have h₁ : P ⟨.inl a,ha⟩ := h0
  have hx0 : x = 0 := by
    funext c
    by_cases hc : c ∈ active d.bounds v
    · change P ⟨.inl c,hc⟩
      apply Bounds.against_scc h₁
      rintro ⟨j,hj⟩ ⟨k,_⟩ he hM
      cases j with
      | inl l =>
        have h := hslow l
        change x l = 0 at he
        rw [drive,ite_eq_left (show l ∈ active d.bounds v from hj),he,H_zero,gate_zero,
          mul_zero,one_mul,zero_add,neg_eq_zero] at h
        exact slow_at_zero hd hs.small.1 hx hY he h k hM
      | inr i => exact fast_at_zero hd hs hx hY he (hfast i) k hM
    · exact hout c hc
  refine ⟨hx0,le_antisymm (hd.1.metzler.nonpos_of_mulVec_nonneg hd.1.stable ?_) hY⟩
  intro i
  have h := hfast i
  rw [hx0,response] at h
  simp only [source,Pi.zero_apply,phi_zero,zero_mul,Finset.sum_const_zero,add_zero] at h
  have hle : (trans d σ (ζ • 0) *ᵥ Y) i ≤ (d.loss.B *ᵥ Y) i := by
    simp only [mulVec,dotProduct]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (trans_range hd hs (ζ • 0) i j).2 (hY j)
  rw [Pi.zero_apply,neg_mulVec,Pi.neg_apply,Loss.D_mulVec]
  linarith only [hle,h]

end Example

end DirectedFastSlow

end
