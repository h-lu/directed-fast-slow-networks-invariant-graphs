module

public import Network.ComponentGrowth

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Signed length inequalities on a single component. Once preceding
components have vanished, only a vanishing regularization error comes
from indices outside this component. -/

namespace Bounds

variable {p m : ℕ} {n : Dims p m} {b : Bounds p m} {v : Vertex p m} {t y δ : ℝ}
  {V dV : ℝ → State n} {u w : b.scc v → ℝ}

def Pairing (b : Bounds p m) (V dV : ℝ → State n) : Prop :=
  ∀ t ≥ 0, ∀ j, sizes (V t) j * (b.damping j * sizes (V t) j -
    (b.influence *ᵥ sizes (V t)) j) ≤ signV j * pairings (V t) (dV t) j

def EarlierZero (b : Bounds p m) (v : Vertex p m) (V : ℝ → State n) : Prop :=
  ∀ j, b.Before j v → ∀ t ≥ 0, sizes (V t) j = 0

def cost (b : Bounds p m) : Vertex p m → ℝ :=
  b.damping + b.influence *ᵥ (1 : Vertex p m → ℝ)

theorem Valid.cost_nn (hb : b.Valid) : 0 ≤ b.cost :=
  add_nonneg (fun j => Comparison.damp_nonneg hb j) (mulVec_nonneg hb.nonneg zero_le_one)

def energy (b : Bounds p m) (v : Vertex p m) (u : b.scc v → ℝ) (X : Vertex p m → ℝ) :=
  b.signPart v u ⬝ᵥ b.portion v X

theorem energy_deriv (b : Bounds p m) (v : Vertex p m) (u : b.scc v → ℝ)
    (hδ : 0 < δ) {d : State n} (hd : HasDerivAt V d t) :
    HasDerivAt (fun s => b.energy v u (smoothSizes δ (V s)))
      (b.energy v u (smoothRates δ (V t) d)) t := by
  unfold energy dotProduct
  exact HasDerivAt.fun_sum (A := fun j s => b.signPart v u j * smoothSizes δ (V s) j.val)
    (A' := fun j => b.signPart v u j * smoothRates δ (V t) d j.val)
    (fun j _ => (smooth_deriv hδ hd _).const_mul _)

theorem energy_cont (b : Bounds p m) (v : Vertex p m) (u : b.scc v → ℝ) :
    Continuous (b.energy v u) :=
  continuous_finsetSum (f := fun j (X : Vertex p m → ℝ) => b.signPart v u j * X j.val) Finset.univ
    (fun j _ => continuous_const.mul (continuous_apply j.val))

theorem local_influence (hb : b.Valid) (h₀ : b.EarlierZero v V)
    (ht : 0 ≤ t) (hδ : 0 < δ) (i : b.scc v) :
    (b.influence *ᵥ smoothSizes δ (V t)) i ≤
      (b.influence *ᵥ extendZero (b.portion v (smoothSizes δ (V t)))) i +
        δ * (b.influence *ᵥ 1) i := by
  simp only [mulVec,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Pi.one_apply,mul_one,mul_comm δ,← mul_add]
  rcases (hb.nonneg i j).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ h.le
  by_cases hj : j ∈ b.scc v
  · rw [extendZero_mem _ hj]
    exact le_add_of_nonneg_right hδ.le
  rw [extendZero_out _ hj,zero_add]
  have h' := smooth_le hδ.le (V t) j
  rwa [h₀ j (before_of_edge hj i.property h) t ht,zero_add] at h'

theorem local_rate (hb : b.Valid) (h₀ : b.EarlierZero v V)
    (hp : b.Pairing V dV) (ht : 0 ≤ t) (hδ : 0 < δ) (y : ℝ) (i : b.scc v) :
    y * (signV i.val * smoothSizes δ (V t) i) -
        (b.W v y *ᵥ b.portion v (smoothSizes δ (V t))) i - δ * b.cost i ≤
      signV i.val * smoothRates δ (V t) (dV t) i := by
  have h := sizes_smooth_ineq hb hδ i (hp t ht i)
  have h' := local_influence hb h₀ ht hδ i
  rw [W_pencil,← extendZero_mulVec,pencil,add_mulVec,Pi.add_apply,mulVec_diagonal,
    extendZero_mem _ i.property,cost,Pi.add_apply]
  change y * (signV i.val * smoothSizes δ (V t) i) -
      ((b.influence *ᵥ extendZero (b.portion v (smoothSizes δ (V t)))) i +
        (signV i.val*y - b.damping i) * smoothSizes δ (V t) i) -
      δ * (b.damping i + (b.influence *ᵥ 1) i) ≤ _
  linarith only [h,h']

theorem energy_ineq (hb : b.Valid) (h₀ : b.EarlierZero v V)
    (hp : b.Pairing V dV) (ht : 0 ≤ t) (hδ : 0 < δ) (y : ℝ) (hu : 0 ≤ u) :
    y * b.energy v u (smoothSizes δ (V t)) -
      (u ᵥ* b.W v y) ⬝ᵥ b.portion v (smoothSizes δ (V t)) -
      δ * (u ⬝ᵥ b.portion v b.cost) ≤ b.energy v u (smoothRates δ (V t) (dV t)) := by
  rw [← dotProduct_mulVec]
  simp only [energy,dotProduct,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (local_rate hb h₀ hp ht hδ y i) (show 0 ≤ u i from hu i)
  unfold signPart portion
  unfold portion at h
  linarith only [h]

end Bounds

end DirectedFastSlow

end
