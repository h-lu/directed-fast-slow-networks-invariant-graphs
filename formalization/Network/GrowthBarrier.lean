module

public import Network.Growth

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! A positive exponential barrier with a smaller exponential subtracted
absorbs inputs from earlier components, even at the diagonal growth rate. -/

namespace Bounds

variable {p m : ℕ} {b : Bounds p m} {v : Vertex p m} {s y r : ℝ}
  {U c : Fin p → ℝ}

def barrier (s r R D t : ℝ) := (2 * Real.exp (r*t) - Real.exp (s*t)) * R * D

theorem barrier_pos {R D t : ℝ} (hs : s < r) (hR : 0 < R) (hD : 0 < D) (ht : 0 ≤ t) :
    0 < barrier s r R D t := by
  have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs.le ht)
  exact mul_pos (mul_pos (by linarith only [h,Real.exp_pos (r*t)]) hR) hD

theorem barrier_deriv (s r R D t : ℝ) :
    HasDerivAt (barrier s r R D)
      (r * barrier s r R D t + (r-s)*R*(Real.exp (s*t)*D)) t := by
  unfold barrier
  have hd (a : ℝ) := ((hasDerivAt_id' t).const_mul a).exp
  convert (((((hd r).const_mul 2).fun_sub (hd s)).mul_const R).mul_const D) using 1
  ring

theorem large_barrier (b : Bounds p m) {v : Vertex p m} {U : Fin p → ℝ}
    (hu : ∀ a, Sum.inl a ∈ b.scc v → 0 < U a) (hs : s < r) (c : Fin p → ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ a, Sum.inl a ∈ b.scc v →
      1 ≤ R * U a ∧ (b.T b.least *ᵥ c) a < (r-s)*R*U a := by
  obtain ⟨A,hA⟩ := (Set.finite_range fun a => 1/U a).bddAbove
  obtain ⟨B,hB⟩ := (Set.finite_range fun a => (b.T b.least *ᵥ c) a / ((r-s)*U a)).bddAbove
  refine ⟨max 1 (max A (B+1)),zero_lt_one.trans_le (le_max_left _ _),fun a ha => ?_⟩
  refine ⟨(div_le_iff₀ (hu a ha)).mp ((hA (mem_range_self a)).trans
    ((le_max_left _ _).trans (le_max_right _ _))),?_⟩
  rw [mul_comm (r-s),mul_assoc]
  exact (div_lt_iff₀ (mul_pos (sub_pos.mpr hs) (hu a ha))).mp
    ((hB (mem_range_self a)).trans_lt ((lt_add_one _).trans_le
      ((le_max_right _ _).trans (le_max_right _ _))))

theorem barrier_input (hb : b.Valid) (ht : b.IterBounded) (hu : 0 ≤ U) (hc : 0 ≤ c)
    (hf : ∀ a, b.Before (.inl a) v → ∀ u : b.SlowCurve, ∀ t ≥ 0,
      u.X t a ≤ c a * Real.exp (s*t) * u.D)
    {u : b.SlowCurve} {t q : ℝ} (ht' : 0 ≤ t) (hq : 0 < q)
    (hl : ∀ a, Sum.inl a ∈ b.scc v → u.X t a ≤ q * U a)
    {a} (ha : Sum.inl a ∈ b.scc v) :
    (b.T b.least *ᵥ u.X t) a ≤
      q * (b.T b.least *ᵥ U) a + (Real.exp (s*t) * u.D) * (b.T b.least *ᵥ c) a := by
  change (b.T b.least *ᵥ u.X t) a ≤ (q • (b.T b.least *ᵥ U) + (Real.exp (s*t) * u.D) • (b.T b.least *ᵥ c)) a
  rw [← mulVec_smul,← mulVec_smul,← mulVec_add]
  simp only [mulVec,dotProduct]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : b.T b.least a j = 0
  · simp [h]
  apply mul_le_mul_of_nonneg_left _ (hb.T_nn (ht.least_nn hb) a j)
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  by_cases hj : Sum.inl j ∈ b.scc v
  · exact (hl j hj).trans (le_add_of_nonneg_right
      (mul_nonneg (mul_pos (Real.exp_pos _) u.pos).le (hc _)))
  have hreach := ((hb.follows_T (ht.causal hb)) h).trans ha.2
  have h₁ := hf j ⟨hreach,fun e => hj ⟨e,hreach⟩⟩ u t ht'
  refine h₁.trans (le_add_of_nonneg_of_le (mul_nonneg hq.le (hu _)) ?_)
  exact le_of_eq (by ring)

theorem slow_growth (hb : b.Valid) (ht : b.IterBounded) (hs : s < r)
    (hy : y ∈ b.rates v) (hyr : y ≤ r)
    (hf : ∀ a, b.Before (.inl a) v → b.Grows (.inl a) s) :
    ∀ a, Sum.inl a ∈ b.scc v → b.Grows (.inl a) r := by
  obtain ⟨w,hw⟩ := hb.right_bound (hb.rate_iff.mp hy).1
  let U := sl w
  have hu (a) (ha : Sum.inl a ∈ b.scc v) : 0 < U a := hw.pos _ ha
  obtain ⟨c,hc,he⟩ := external_column hf
  obtain ⟨R,hR,hbarr⟩ := b.large_barrier hu hs c
  let J := {a : Fin p | Sum.inl a ∈ b.scc v}
  intro a ha
  refine ⟨2*R*U a,mul_nonneg (by positivity) (hu a ha).le,?_⟩
  intro u T hT
  let q := barrier s r R u.D
  let q' := fun t => r * q t + (r-s)*R*(Real.exp (s*t)*u.D)
  have hq (t) (ht : 0 ≤ t) : 0 < q t := barrier_pos hs hR u.pos ht
  let g := fun t (i : J) => u.X t i.val ^ 2 - (q t * U i.val) ^ 2
  let g' := fun t (i : J) => u.dSq t i.val - 2 * (q t * U i.val) * (q' t * U i.val)
  have hd (t) (ht' : t ∈ Icc 0 T) (i : J) : HasDerivAt (fun s => g s i) (g' t i) t := by
    have h₁ : HasDerivAt q (q' t) t := barrier_deriv s r R u.D t
    have h₂ : HasDerivAt (fun t => (q t * U i.val)^2)
        (2 * (q t * U i.val) * (q' t * U i.val)) t := by
      simpa [Pi.pow_def] using (h₁.mul_const (U i.val)).pow 2
    exact (u.deriv t ht'.1 i).fun_sub h₂
  have hinit : g 0 ≤ 0 := by
    intro i
    have hle : u.X 0 i ≤ q 0 * U i := by
      have h := mul_le_mul_of_nonneg_right (hbarr _ i.property).1 u.pos.le
      simp only [q,barrier,mul_zero,Real.exp_zero]
      linarith only [u.initial i,h]
    exact sub_nonpos.mpr (pow_le_pow_left₀ (u.nonneg _ le_rfl i) hle 2)
  have contact (t) (ht' : t ∈ Icc 0 T) (hg : g t ≤ 0) (i : J)
      (hi : g t i = 0) : g' t i < 0 := by
    have hq' := hq t ht'.1
    have hl (j) (hj : Sum.inl j ∈ b.scc v) : u.X t j ≤ q t * U j :=
      le_of_sq_le_sq (sub_nonpos.mp (hg ⟨j,hj⟩)) (mul_pos hq' (hu _ hj)).le
    have hi' : u.X t i = q t * U i := (hl i i.property).antisymm
      (le_of_sq_le_sq (sub_eq_zero.mp hi).ge (u.nonneg t ht'.1 i))
    have hin := barrier_input hb ht hw.sl_nn hc he ht'.1 hq' hl i.property
    have hT := hw.T_le hb (ht.causal hb) (hw.least hb (hb.rate_nn hy) ht) i i.property
    have htu : (b.T b.least *ᵥ U) i ≤ r * U i :=
      hT.trans (mul_le_mul_of_nonneg_right hyr (hu _ i.property).le)
    have he' : (b.T b.least *ᵥ u.X t) i < q' t * U i := by
      apply lt_of_le_of_lt hin
      unfold q'
      linarith only [mul_le_mul_of_nonneg_left htu hq'.le,
        mul_lt_mul_of_pos_left (hbarr _ i.property).2 (mul_pos (Real.exp_pos (s*t)) u.pos)]
    have hd' := u.upper t ht'.1 i
    rw [hi'] at hd'
    exact sub_neg.mpr (hd'.trans_lt (mul_lt_mul_of_pos_left he'
      (mul_pos two_pos (mul_pos hq' (hu _ i.property)))))
  have hle := le_of_sq_le_sq
    (sub_nonpos.mp (vector_barrier hd hinit contact T (right_mem_Icc.mpr hT) ⟨a,ha⟩))
    (mul_pos (hq T hT) (hu _ ha)).le
  refine hle.trans ?_
  simp only [q,barrier]
  linarith only [mul_pos (mul_pos (mul_pos (Real.exp_pos (s*T)) hR) u.pos) (hu _ ha)]

end Bounds

end DirectedFastSlow

end
