module

public import Network.Slope
public import Network.Critical

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Growth bounds for pairs of histories. The comparison uses squared
lengths to allow zeros. Only slow lengths are evolved, since the Riccati
estimate already bounds all fast lengths along pairs on the graph. -/

namespace Bounds

variable {p m : ℕ} {b : Bounds p m} {v j : Vertex p m} {y r C : ℝ}

structure SlowCurve (b : Bounds p m) where
  D : ℝ
  pos : 0 < D
  X : ℝ → Fin p → ℝ
  dSq : ℝ → Fin p → ℝ
  nonneg : ∀ t ≥ 0, 0 ≤ X t
  initial : ∀ a, X 0 a ≤ D
  deriv : ∀ t ≥ 0, ∀ a, HasDerivAt (fun s => X s a ^ 2) (dSq t a) t
  upper : ∀ t ≥ 0, ∀ a, dSq t a ≤ 2 * X t a * (b.T b.least *ᵥ X t) a

def Envelope (b : Bounds p m) (j : Vertex p m) (r C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ u : b.SlowCurve, ∀ t ≥ 0, col b.least (u.X t) j ≤ C * Real.exp (r*t) * u.D

def Grows (b : Bounds p m) (j : Vertex p m) (r : ℝ) : Prop := ∃ C, b.Envelope j r C

theorem Grows.mono (h : b.Grows j y) (hyr : y ≤ r) : b.Grows j r := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun u t ht => (h u t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hyr ht)) hC)
      u.pos.le

theorem common_below (b : Bounds p m) (v : Vertex p m) (y : ℝ)
    (h : ∀ a, b.Before (.inl a) v → ∃ s < y, b.Grows (.inl a) s) :
    ∃ s < y, ∀ a, b.Before (.inl a) v → b.Grows (.inl a) s := by
  suffices ∀ I : Finset (Fin p), ∃ s < y, ∀ a ∈ I, b.Before (.inl a) v → b.Grows (.inl a) s by
    obtain ⟨s,hs,h⟩ := this Finset.univ
    exact ⟨s,hs,fun a => h _ (Finset.mem_univ a)⟩
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨y-1,by linarith,by simp⟩
  | @insert a I _ ih =>
    obtain ⟨s,hs,h'⟩ := ih
    by_cases ha : b.Before (.inl a) v
    · obtain ⟨t,ht,hg⟩ := h a ha
      refine ⟨max s t,max_lt hs ht,?_⟩
      intro j hj hj'
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hg.mono (le_max_right _ _)
      · exact (h' j hj hj').mono (le_max_left _ _)
    · refine ⟨s,hs,?_⟩
      intro j hj hj'
      exact h' j (Finset.mem_of_mem_insert_of_ne hj (by rintro rfl; contradiction)) hj'

theorem external_column
    (h : ∀ a, b.Before (.inl a) v → b.Grows (.inl a) r) :
    ∃ c : Fin p → ℝ, 0 ≤ c ∧ ∀ a, b.Before (.inl a) v →
      ∀ u : b.SlowCurve, ∀ t ≥ 0, u.X t a ≤ c a * Real.exp (r*t) * u.D := by
  have g (a) : ∃ C : ℝ, 0 ≤ C ∧ (b.Before (.inl a) v →
      ∀ u : b.SlowCurve, ∀ t ≥ 0, u.X t a ≤ C * Real.exp (r*t) * u.D) := by
    by_cases ha : b.Before (.inl a) v
    · obtain ⟨C,hC,hg⟩ := h a ha
      exact ⟨C,hC,fun _ => hg⟩
    · exact ⟨0,le_rfl,fun h' => False.elim (ha h')⟩
  choose c hc hg using g
  exact ⟨c,hc,hg⟩

theorem fast_growth (hb : b.Valid) (ht : b.IterBounded) {i : Fin m}
    (h : ∀ a, b.Reaches (.inl a) (.inr i) → b.Grows (.inl a) r) :
    b.Grows (.inr i) r := by
  have g (a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : b.SlowCurve, ∀ t ≥ 0,
      b.least i a * u.X t a ≤ C * Real.exp (r*t) * u.D := by
    by_cases ha : b.least i a = 0
    · exact ⟨0,le_rfl,by simp [ha]⟩
    obtain ⟨C,hC,hg⟩ := h a (ht.causal hb ha)
    refine ⟨b.least i a * C,mul_nonneg (ht.least_nn hb i a) hC,fun u t ht' => ?_⟩
    rw [mul_assoc (b.least i a) C, mul_assoc (b.least i a)]
    exact mul_le_mul_of_nonneg_left (hg u t ht') (ht.least_nn hb i a)
  choose c hc hg using g
  refine ⟨∑ a, c a, Finset.sum_nonneg (fun a _ => hc a),fun u t ht' => ?_⟩
  rw [Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_le_sum (s := Finset.univ) fun a _ => hg a u t ht'

end Bounds

end DirectedFastSlow

end
