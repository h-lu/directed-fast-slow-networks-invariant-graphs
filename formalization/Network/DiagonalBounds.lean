module

public import Network.Kernel

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Diagonal component estimates at any admissible rate, including an
isolated admissible point. Neither bound uses strict separation. -/

namespace Bounds

variable {p m : ℕ} {b : Bounds p m} {v : Vertex p m} {y : ℝ}
  {x : Vertex p m → ℝ} {S : Matrix (Fin m) (Fin p) ℝ}

structure RightBound (b : Bounds p m) (v : Vertex p m) (y : ℝ) (x : Vertex p m → ℝ)
    : Prop extends b.Supported v x where
  slow : ∀ a, Sum.inl a ∈ b.scc v → (b.K *ᵥ x) (.inl a) ≤ y * sl x a
  fast : ∀ i, Sum.inr i ∈ b.scc v → (b.K *ᵥ x) (.inr i) ≤ (b.cap-y) * fa x i

structure LeftBound (b : Bounds p m) (v : Vertex p m) (y : ℝ) (x : Vertex p m → ℝ)
    : Prop extends b.Supported v x where
  slow : ∀ a, Sum.inl a ∈ b.scc v → (x ᵥ* b.K) (.inl a) ≤ y * sl x a
  fast : ∀ i, Sum.inr i ∈ b.scc v → (x ᵥ* b.K) (.inr i) ≤ (b.cap-y) * fa x i

theorem Valid.right_bound (hb : b.Valid) (hy : sa (b.W v y) ≤ 0) :
    ∃ x, b.RightBound v y x := by
  obtain ⟨w,hw,he⟩ := hb.right_weight v y
  refine ⟨w,hw,fun a ha => ?_,fun i hi => ?_⟩
  · rw [K_eq,add_mulVec,Pi.add_apply,mulVec_diagonal,he _ ha,damping_slow,signV_slow,
      Sum.elim_inl,zero_mul,add_zero]
    unfold sl
    linarith only [mul_nonpos_of_nonpos_of_nonneg hy (hw.pos _ ha).le]
  · rw [K_eq,add_mulVec,Pi.add_apply,mulVec_diagonal,he _ hi,damping_fast,signV_fast,
      Sum.elim_inr]
    unfold fa
    linarith only [mul_nonpos_of_nonpos_of_nonneg hy (hw.pos _ hi).le]

theorem Valid.left_bound (hb : b.Valid) (hy : sa (b.W v y) ≤ 0) :
    ∃ x, b.LeftBound v y x := by
  obtain ⟨w,hw,he⟩ := hb.left_weight v y
  refine ⟨w,hw,fun a ha => ?_,fun i hi => ?_⟩
  · rw [K_eq,vecMul_add,Pi.add_apply,vecMul_diagonal,he _ ha,damping_slow,signV_slow,
      Sum.elim_inl,mul_zero,add_zero]
    unfold sl
    linarith only [mul_nonpos_of_nonpos_of_nonneg hy (hw.pos _ ha).le]
  · rw [K_eq,vecMul_add,Pi.add_apply,vecMul_diagonal,he _ hi,damping_fast,signV_fast,
      Sum.elim_inr]
    unfold fa
    linarith only [mul_nonpos_of_nonpos_of_nonneg hy (hw.pos _ hi).le]

theorem RightBound.col_le (h : b.RightBound v y x) (hb : b.Valid) (hc : b.Causal S)
    (hz : ∀ i, Sum.inr i ∈ b.scc v → (S *ᵥ sl x) i ≤ fa x i) {j} (hj : j ∈ b.scc v) :
    (b.K *ᵥ col S (sl x)) j ≤ (b.K *ᵥ x) j := by
  refine hb.follows_K.right_le hb.K_nn (hc.col h.sl_down) h.nonneg ?_ (i := j) hj
  rintro (a|i) ha
  · exact le_rfl
  · exact hz i ha

theorem LeftBound.row_le (h : b.LeftBound v y x) (hb : b.Valid) (hc : b.Causal S)
    (hz : ∀ a, Sum.inl a ∈ b.scc v → (fa x ᵥ* S) a ≤ sl x a) {j} (hj : j ∈ b.scc v) :
    (row S (fa x) ᵥ* b.K) j ≤ (x ᵥ* b.K) j := by
  refine hb.follows_K.left_le hb.K_nn (hc.row h.fa_up) h.nonneg ?_ (j := j) hj
  rintro (a|i) ha
  · exact hz a ha
  · exact le_rfl

theorem RightBound.T_le (h : b.RightBound v y x) (hb : b.Valid) (hc : b.Causal S)
    (hz : ∀ i, Sum.inr i ∈ b.scc v → (S *ᵥ sl x) i ≤ fa x i)
    (a) (ha : Sum.inl a ∈ b.scc v) : (b.T S *ᵥ sl x) a ≤ y * sl x a := by
  rw [← K_slow]
  exact (h.col_le hb hc hz ha).trans (h.slow a ha)

theorem LeftBound.Q_le (h : b.LeftBound v y x) (hb : b.Valid) (hc : b.Causal S)
    (hz : ∀ a, Sum.inl a ∈ b.scc v → (fa x ᵥ* S) a ≤ sl x a)
    (i) (hi : Sum.inr i ∈ b.scc v) : (fa x ᵥ* b.Q S) i ≤ (b.cap-y) * fa x i := by
  rw [← K_fast]
  exact (h.row_le hb hc hz hi).trans (h.fast i hi)

theorem RightBound.iter (h : b.RightBound v y x) (hb : b.Valid) (hy : 0 ≤ y)
    (n : ℕ) : ∀ i, Sum.inr i ∈ b.scc v → (b.iter n *ᵥ sl x) i ≤ fa x i := by
  induction n with
  | zero =>
    intro i _
    rw [Bounds.iter,zero_mulVec]
    exact h.fa_nn i
  | succ n ih =>
    intro i hi
    have hc := hb.causal_iter n
    have h₁ := (h.col_le hb hc ih hi).trans (h.fast i hi)
    have h₂ : (b.iter n *ᵥ (b.T (b.iter n) *ᵥ sl x)) i ≤ (b.iter n *ᵥ (y • sl x)) i :=
      hc.right_le (hb.iter_nn n) ((hb.follows_T hc).down h.sl_down)
        (fun a => mul_nonneg hy (h.sl_nn a)) (h.T_le hb hc ih) hi
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul] at h₂
    rw [Bounds.iter,← mul_le_mul_iff_right₀ b.cap_pos,← K_col]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (ih i hi) hy]

theorem LeftBound.iter (h : b.LeftBound v y x) (hb : b.Valid) (hy : y ≤ b.cap)
    (n : ℕ) : ∀ a, Sum.inl a ∈ b.scc v → (fa x ᵥ* b.iter n) a ≤ sl x a := by
  induction n with
  | zero =>
    intro a _
    rw [Bounds.iter,vecMul_zero]
    exact h.sl_nn a
  | succ n ih =>
    intro a ha
    have hc := hb.causal_iter n
    have h₁ := (h.row_le hb hc ih ha).trans (h.slow a ha)
    have h₂ : ((fa x ᵥ* b.Q (b.iter n)) ᵥ* b.iter n) a ≤
        (((b.cap-y) • fa x) ᵥ* b.iter n) a :=
      hc.left_le (hb.iter_nn n) ((hb.follows_Q hc).up h.fa_up)
        (fun i => mul_nonneg (sub_nonneg.mpr hy) (h.fa_nn i)) (h.Q_le hb hc ih) ha
    rw [smul_vecMul,Pi.smul_apply,smul_eq_mul] at h₂
    rw [Bounds.iter,← mul_le_mul_iff_right₀ b.cap_pos,← K_row]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (ih a ha) (sub_nonneg.mpr hy)]

theorem RightBound.least (h : b.RightBound v y x) (hb : b.Valid) (hy : 0 ≤ y)
    (ht : b.IterBounded) (i) (hi : Sum.inr i ∈ b.scc v) :
    (b.least *ᵥ sl x) i ≤ fa x i := by
  have hc : Continuous (fun S : Matrix (Fin m) (Fin p) ℝ => (S *ᵥ sl x) i) :=
    (continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)
  exact le_of_tendsto ((hc.tendsto _).comp (ht.tendsto hb))
    (Eventually.of_forall fun n => h.iter hb hy n i hi)

theorem LeftBound.least (h : b.LeftBound v y x) (hb : b.Valid) (hy : y ≤ b.cap)
    (ht : b.IterBounded) (a) (ha : Sum.inl a ∈ b.scc v) :
    (fa x ᵥ* b.least) a ≤ sl x a := by
  have hc : Continuous (fun S : Matrix (Fin m) (Fin p) ℝ => (fa x ᵥ* S) a) :=
    (continuous_apply a).comp (continuous_const.matrix_vecMul continuous_id)
  exact le_of_tendsto ((hc.tendsto _).comp (ht.tendsto hb))
    (Eventually.of_forall fun n => h.iter hb hy n a ha)

end Bounds

end DirectedFastSlow

end
