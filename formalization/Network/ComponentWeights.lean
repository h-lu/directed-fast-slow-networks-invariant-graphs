module

public import Network.Weights

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Ambient weights with exactly one strongly connected component as support. -/

variable {p m : ℕ}

namespace Bounds

variable {b : Bounds p m} {v : Vertex p m} {y : ℝ} {w : Vertex p m → ℝ}

structure Supported (b : Bounds p m) (v : Vertex p m) (w : Vertex p m → ℝ) : Prop where
  pos : ∀ i ∈ b.scc v, 0 < w i
  off : ∀ i ∉ b.scc v, w i = 0

theorem Supported.nonneg (h : b.Supported v w) : 0 ≤ w := by
  intro i
  by_cases hi : i ∈ b.scc v
  · exact (h.pos i hi).le
  · exact (h.off i hi).ge

theorem Supported.mem (h : b.Supported v w) {i} (hi : w i ≠ 0) : i ∈ b.scc v := by
  by_contra hn
  exact hi (h.off i hn)

theorem Supported.self (h : b.Supported v w) : 0 < w v := h.pos _ (b.mem_own _)

theorem supported_extend {x : b.scc v → ℝ} (h : ∀ i, 0 < x i) :
    b.Supported v (extendZero x) :=
  ⟨fun i hi => by rw [extendZero_mem x hi]; exact h _, fun _ hi => extendZero_out x hi⟩

theorem Valid.left_weight (hb : b.Valid) (v) (y : ℝ) :
    ∃ w, b.Supported v w ∧ ∀ i ∈ b.scc v,
      (w ᵥ* b.influence) i = (b.damping i - signV i * y + sa (b.W v y)) * w i := by
  obtain ⟨x,hx,he⟩ := hb.W_left_eigen v y
  refine ⟨extendZero x, supported_extend hx, fun i hi => ?_⟩
  have h := extendZero_vecMul (M := b.pencil y) x ⟨i,hi⟩
  rw [← W_pencil, he] at h
  simp only [pencil, vecMul_add, Pi.add_apply, vecMul_diagonal, Pi.smul_apply, smul_eq_mul,
    extendZero_mem x hi] at h
  rw [extendZero_mem x hi]
  linarith only [h]

theorem Valid.right_weight (hb : b.Valid) (v) (y : ℝ) :
    ∃ w, b.Supported v w ∧ ∀ i ∈ b.scc v,
      (b.influence *ᵥ w) i = (b.damping i - signV i * y + sa (b.W v y)) * w i := by
  obtain ⟨x,hx,he⟩ := hb.W_eigen v y
  refine ⟨extendZero x, supported_extend hx, fun i hi => ?_⟩
  have h := extendZero_mulVec (M := b.pencil y) x ⟨i,hi⟩
  rw [← W_pencil, he] at h
  simp only [pencil, add_mulVec, Pi.add_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
    extendZero_mem x hi] at h
  rw [extendZero_mem x hi]
  linarith only [h]

theorem Supported.input_zero (h : b.Supported v w) (hb : b.Valid)
    {j : Vertex p m} (hj : j ∉ b.scc v) (hn : ¬ b.Before j v) :
    (w ᵥ* b.influence) j = 0 := by
  rw [vecMul, dotProduct]
  refine Finset.sum_eq_zero fun i _ => ?_
  change w i * b.influence i j = 0
  by_cases hi : i ∈ b.scc v
  · have ha : b.influence i j = 0 :=
      le_antisymm (le_of_not_gt (fun hp => hn (before_of_edge hj hi hp))) (hb.nonneg i j)
    rw [ha, mul_zero]
  · rw [h.off i hi, zero_mul]

theorem Supported.output_zero (h : b.Supported v w) (hb : b.Valid)
    {i : Vertex p m} (hi : i ∉ b.scc v) (hn : ¬ b.Before v i) :
    (b.influence *ᵥ w) i = 0 := by
  rw [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  change b.influence i j * w j = 0
  by_cases hj : j ∈ b.scc v
  · have ha : b.influence i j = 0 := by
      refine le_antisymm (le_of_not_gt fun hp => hn ?_) (hb.nonneg i j)
      have h' := hj.1.trans (edge hp)
      exact ⟨h', fun h'' => hi ⟨h',h''⟩⟩
    rw [ha, zero_mul]
  · rw [h.off j hj, mul_zero]

/-- This includes critical rates. No gap inside a component is required. -/
theorem Valid.exists_left_bound [NeZero m] (hb : b.Valid) (hp : b.Passes) (v) :
    ∃ y w, 0 < y ∧ b.Supported v w ∧ ∀ j, ¬b.Before j v →
      (w ᵥ* b.influence) j ≤ (b.damping j - signV j * y) * w j := by
  obtain ⟨y,hy,hsa⟩ := hb.positive_rate hp v
  obtain ⟨w,hw,he⟩ := hb.left_weight v y
  refine ⟨y,w,hy,hw,fun j hj => ?_⟩
  by_cases h : j ∈ b.scc v
  · rw [he j h]
    exact mul_le_mul_of_nonneg_right (add_le_of_nonpos_right hsa) (hw.nonneg j)
  · rw [hw.input_zero hb h hj, hw.off _ h, mul_zero]

end Bounds

end DirectedFastSlow

end
