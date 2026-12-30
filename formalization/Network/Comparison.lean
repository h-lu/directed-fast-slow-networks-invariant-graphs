module

public import Network.ComponentWeights
public import Network.Decay

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Comparison with data at opposite ends of a finite interval (paper §2).
The signed sum of block lengths uses the positive left vector of the pencil.
A smoothing of size exp(-s) is allowed at interval length s. -/

variable {p m : ℕ} {b : Bounds p m} {M : ℝ}

/-- The inequalities for regularized lengths, in backwards time.
They are derived for the original trajectories in the next module. -/
structure Comparison (b : Bounds p m) (M : ℝ) where
  s : ℝ
  hs : 0 ≤ s
  X : ℝ → Vertex p m → ℝ
  dX : ℝ → Vertex p m → ℝ
  nonneg : ∀ t ∈ Icc 0 s, 0 ≤ X t
  initial : ∀ a, X 0 (.inl a) ≤ Real.exp (-s)
  bounded : ∀ t ∈ Icc 0 s, ∀ i, X t (.inr i) ≤ M
  deriv : ∀ t ∈ Icc 0 s, ∀ j, HasDerivAt (fun u => X u j) (dX t j) t
  inequality : ∀ t ∈ Icc 0 s, ∀ j,
    b.damping j * X t j - (b.influence *ᵥ X t) j - b.damping j * Real.exp (-s) ≤
      signV j * dX t j

namespace Comparison

variable {v : Vertex p m} {w : Vertex p m → ℝ}

def signed (w : Vertex p m → ℝ) : Vertex p m → ℝ := fun j => w j * signV j

def slow (w : Vertex p m → ℝ) : Vertex p m → ℝ :=
  Sum.elim (fun a => w (.inl a)) (fun _ => 0)

def external (b : Bounds p m) (v : Vertex p m) (w : Vertex p m → ℝ) : Vertex p m → ℝ :=
  fun j => if b.Before j v then (w ᵥ* b.influence) j else 0

theorem dot_deriv (w : Vertex p m → ℝ) (u : Comparison b M) (t) (ht : t ∈ Icc 0 u.s) :
    HasDerivAt (fun r => w ⬝ᵥ u.X r) (w ⬝ᵥ u.dX t) t :=
  HasDerivAt.fun_sum (A := fun j r => w j * u.X r j)
    (A' := fun j => w j * u.dX t j) fun j _ => (u.deriv t ht j).const_mul _

theorem total_eq (w z : Vertex p m → ℝ) :
    w ⬝ᵥ z = signed w ⬝ᵥ z + 2 * (slow w ⬝ᵥ z) := by
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  rintro (a|i) _ <;> simp [signed, slow]
  ring

theorem signed_upper (hw : 0 ≤ w) (u : Comparison b M) (t) (ht : t ∈ Icc 0 u.s) :
    signed w ⬝ᵥ u.X t ≤ ∑ j, w j * |M| := by
  refine Finset.sum_le_sum ?_
  rintro (a|i) _
  · simp only [signed, signV_slow, mul_neg, mul_one, neg_mul]
    exact (neg_nonpos.mpr (mul_nonneg (hw _) (u.nonneg t ht _))).trans
      (mul_nonneg (hw _) (abs_nonneg _))
  · simp only [signed, signV_fast, mul_one]
    exact mul_le_mul_of_nonneg_left ((u.bounded t ht i).trans (le_abs_self _)) (hw _)

theorem initial_le (hw : 0 ≤ w) (u : Comparison b M) :
    slow w ⬝ᵥ u.X 0 ≤ (∑ j, w j) * Real.exp (-u.s) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  rintro (a|i) _
  · exact mul_le_mul_of_nonneg_left (u.initial a) (hw _)
  · simp only [slow, Sum.elim_inr, zero_mul]
    exact mul_nonneg (hw _) (Real.exp_pos _).le

theorem damp_nonneg (hb : b.Valid) (i) : 0 ≤ b.damping i := by
  cases i with
  | inl => exact le_rfl
  | inr i => exact (hb.1.1 i).le

theorem damp_dot_nonneg (hb : b.Valid) (hw : 0 ≤ w) : 0 ≤ w ⬝ᵥ b.damping :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (damp_nonneg hb i)

theorem signed_ineq (hw : b.Supported v w) {y : ℝ}
    (he : ∀ j, ¬ b.Before j v →
      (w ᵥ* b.influence) j ≤ (b.damping j - signV j * y) * w j)
    (u : Comparison b M) (t) (ht : t ∈ Icc 0 u.s) :
    y * (signed w ⬝ᵥ u.X t) -
      (external b v w ⬝ᵥ u.X t + (w ⬝ᵥ b.damping) * Real.exp (-u.s)) ≤
      signed w ⬝ᵥ u.dX t := by
  have h₁ : y * (signed w ⬝ᵥ u.X t) - external b v w ⬝ᵥ u.X t +
      (w ᵥ* b.influence) ⬝ᵥ u.X t ≤ ∑ j, w j * (b.damping j * u.X t j) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : b.Before j v
    · have hj' : j ∉ b.scc v := fun h => hj.2 h.1
      simp [external, hj, signed, hw.off _ hj']
    · simp only [external, ite_eq_right hj, signed, zero_mul, sub_zero]
      linarith only [mul_le_mul_of_nonneg_right (he j hj) (u.nonneg t ht j)]
  rw [← dotProduct_mulVec] at h₁
  have h₂ : (∑ j, w j * (b.damping j * u.X t j)) - w ⬝ᵥ (b.influence *ᵥ u.X t) -
      (w ⬝ᵥ b.damping) * Real.exp (-u.s) ≤ signed w ⬝ᵥ u.dX t := by
    simp only [dotProduct, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    unfold signed
    linarith only [mul_le_mul_of_nonneg_left (u.inequality t ht j) (hw.nonneg j)]
  linarith only [h₁,h₂]

theorem slow_ineq (hb : b.Valid) (hw : b.Supported v w) {y : ℝ}
    (he : ∀ j, ¬ b.Before j v →
      (w ᵥ* b.influence) j ≤ (b.damping j - signV j * y) * w j)
    {k : ℝ} (hk : ∀ j, b.damping j - signV j * y ≤ k)
    (u : Comparison b M) (t) (ht : t ∈ Icc 0 u.s) :
    slow w ⬝ᵥ u.dX t ≤ 2*k * (slow w ⬝ᵥ u.X t) +
      (k * (signed w ⬝ᵥ u.X t) + external b v w ⬝ᵥ u.X t) := by
  have h₁ : slow w ⬝ᵥ u.dX t ≤ w ⬝ᵥ (b.influence *ᵥ u.X t) := by
    refine Finset.sum_le_sum ?_
    rintro (a|i) _
    · apply mul_le_mul_of_nonneg_left _ (hw.nonneg _)
      simpa only [Bounds.damping_slow, signV_slow, zero_mul, zero_sub, sub_zero,
        neg_one_mul, neg_le_neg_iff] using u.inequality t ht (.inl a)
    · simp only [slow, Sum.elim_inr, zero_mul]
      exact mul_nonneg (hw.nonneg _) (mulVec_nonneg hb.nonneg (u.nonneg t ht) _)
  have h₂ : (w ᵥ* b.influence) ⬝ᵥ u.X t ≤ k * (w ⬝ᵥ u.X t) + external b v w ⬝ᵥ u.X t := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_assoc, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (u.nonneg t ht j)
    by_cases hj : b.Before j v
    · have hj' : j ∉ b.scc v := fun h => hj.2 h.1
      simp [external, hj, hw.off _ hj']
    · simpa [external, hj] using
        (he j hj).trans (mul_le_mul_of_nonneg_right (hk j) (hw.nonneg j))
  rw [dotProduct_mulVec] at h₁
  rw [total_eq w (u.X t)] at h₂
  linarith only [h₁,h₂]

theorem external_bound (hb : b.Valid) (hw : b.Supported v w)
    (ih : ∀ j, b.Before j v → ExpBound (s (b := b) (M := M)) (fun u t => u.X t j)) :
    ExpBound (s (b := b) (M := M)) (fun u t => external b v w ⬝ᵥ u.X t) := by
  refine ExpBound.sum (g := fun j (u : Comparison b M) t => external b v w j * u.X t j)
    Finset.univ (fun j _ => ?_)
  by_cases h : b.Before j v
  · apply (ih j h).mul
    rw [external, ite_eq_left h, vecMul, dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw.nonneg i) (hb.nonneg i j)
  · exact ExpBound.nonpos (by simp [external,h])

theorem vertex_bound [NeZero m] (hb : b.Valid) (hp : b.Passes) (M : ℝ) (v) :
    ExpBound (s (b := b) (M := M)) (fun u t => u.X t v) := by
  induction v using b.before_wf.induction with
  | h v ih =>
    obtain ⟨y,w,hy,hw,he⟩ := hb.exists_left_bound hp v
    have hf := external_bound hb hw ih
    have hd := (ExpBound.base (s (b := b) (M := M))).mul (damp_dot_nonneg hb hw.nonneg)
    have hE : ExpBound (s (b := b) (M := M)) (fun u t => signed w ⬝ᵥ u.X t) :=
      ExpBound.from_end hy (signed_upper hw.nonneg) (dot_deriv _) (signed_ineq hw he) (hf.add hd)
    obtain ⟨B,hB⟩ := (Set.finite_range (fun j => b.damping j - signV j * y)).bddAbove
    have hk (j) : b.damping j - signV j * y ≤ max 0 B :=
      (hB (mem_range_self j)).trans (le_max_right _ _)
    have hx : ExpBound (s (b := b) (M := M)) (fun u t => slow w ⬝ᵥ u.X t) :=
      ExpBound.from_start (initial_le hw.nonneg) (dot_deriv _) (slow_ineq hb hw he hk)
        ((hE.mul (le_max_left 0 B)).add hf)
    refine ((hE.add (hx.mul zero_le_two)).mul (inv_nonneg.mpr hw.self.le)).mono ?_
    intro u t ht
    rw [← total_eq, le_inv_mul_iff₀ hw.self]
    exact Finset.single_le_sum (f := fun i => w i * u.X t i)
      (fun i _ => mul_nonneg (hw.nonneg i) (u.nonneg t ht i)) (Finset.mem_univ v)

/-- All terminal errors are controlled by the same constants at fixed numerical data. -/
theorem terminal [NeZero m] (hb : b.Valid) (hp : b.Passes) (M : ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ u : Comparison b M, ∀ j,
      u.X 0 j ≤ C * Real.exp (-c * u.s) := by
  obtain ⟨C,k,c,hC,_,hc,h⟩ := ExpBound.sum (L := s (b := b) (M := M))
    (g := fun j u t => u.X t j) Finset.univ (fun j _ => vertex_bound hb hp M j)
  refine ⟨C+1,c,by positivity,hc,fun u j => ?_⟩
  have h' := h u 0 (left_mem_Icc.mpr u.hs)
  rw [mul_zero, zero_sub, ← neg_mul] at h'
  exact (Finset.single_le_sum (f := u.X 0)
    (fun i _ => u.nonneg 0 (left_mem_Icc.mpr u.hs) i) (Finset.mem_univ j)).trans
    (h'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.exp_pos _).le))

end Comparison

end DirectedFastSlow

end
