module

public import Network.ObstructionWeights
public import Network.IntegratingFactor
public import Network.Comparison

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Exclusion of a bounded nonnegative tail. The critical weight is the supremum
of rates with a bounded weighted trajectory. A second nearby positive left
vector turns control of the signed sum into control of every coordinate. -/

variable {p m : ℕ} {b : Bounds p m} {v : Vertex p m} {τ a : ℝ}
variable {w : Vertex p m → ℝ}

structure Tail (b : Bounds p m) (v : Vertex p m) (τ : ℝ) where
  X : ℝ → Vertex p m → ℝ
  dX : ℝ → Vertex p m → ℝ
  nonneg : ∀ t ≥ 0, 0 ≤ X t
  bounded : ∃ C, ∀ t ≥ 0, ∀ j ∈ b.scc v, X t j ≤ C
  positive : ∃ i, Sum.inr i ∈ b.scc v ∧ 0 < X 0 (.inr i)
  deriv : ∀ t ≥ 0, ∀ j, HasDerivAt (fun s => X s j) (dX t j) t
  inequality : ∀ t ≥ 0, ∀ j ∈ b.scc v,
    (1-τ) * (b.influence *ᵥ X t) j - (b.damping j + τ) * X t j ≤ signV j * dX t j

namespace Tail

open Comparison

variable (u : Tail b v τ)

def rates (u : Tail b v τ) : Set ℝ :=
  {y | ∃ C, ∀ t ≥ 0, ∀ j ∈ b.scc v, Real.exp (y*t) * u.X t j ≤ C}

theorem zero_mem : 0 ∈ u.rates := by
  obtain ⟨C,hC⟩ := u.bounded
  exact ⟨C,fun t ht j hj => by simpa using hC t ht j hj⟩

theorem rates_le (hb : b.Valid) (ht : τ ≤ 1) {z} (hz : z ∈ u.rates) :
    z ≤ b.maxRate := by
  obtain ⟨i,hi,hp⟩ := u.positive
  obtain ⟨C,hC⟩ := hz
  apply le_trans _ (hb.rate_bound i ht)
  by_contra! h
  have hmono : MonotoneOn (fun t => Real.exp ((b.loss.γ i + τ)*t) * u.X t (.inr i)) (Ici 0) := by
    refine factor_mono (g := fun t => u.X t (.inr i)) (g' := fun t => u.dX t (.inr i))
      (convex_Ici _) (fun t ht => u.deriv t ht _) ?_
    intro t htt
    have h₁ := u.inequality t htt _ hi
    rw [signV_fast, one_mul, Bounds.damping_fast] at h₁
    have h₂ := mul_nonneg (sub_nonneg.mpr ht) (mulVec_nonneg hb.nonneg (u.nonneg t htt) (.inr i))
    linarith only [h₁,h₂]
  exact hp.not_ge (nonpos_of_bounded_factor hmono h (fun t ht => hC t ht _ hi) 0 le_rfl)

theorem rates_bdd (hb : b.Valid) (ht : τ ≤ 1) : BddAbove u.rates :=
  ⟨b.maxRate,fun _ hz => u.rates_le hb ht hz⟩

def α (u : Tail b v τ) : ℝ := sSup u.rates

theorem α_mem (hb : b.Valid) (ht : τ ≤ 1) : u.α ∈ Icc 0 b.maxRate :=
  ⟨le_csSup (u.rates_bdd hb ht) u.zero_mem,
    csSup_le ⟨_,u.zero_mem⟩ fun _ hz => u.rates_le hb ht hz⟩

theorem signed_le (hw : 0 ≤ w) (t) (ht : 0 ≤ t) :
    |signed w ⬝ᵥ u.X t| ≤ w ⬝ᵥ u.X t := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  rintro (a|i) _
  · simp only [signed,signV_slow,mul_neg,mul_one,neg_mul,abs_neg]
    exact (abs_of_nonneg (mul_nonneg (hw _) (u.nonneg t ht _))).le
  · simp only [signed,signV_fast,mul_one]
    exact (abs_of_nonneg (mul_nonneg (hw _) (u.nonneg t ht _))).le

theorem signed_bounded (hw : b.Supported v w) {z} (hz : z ∈ u.rates) :
    ∃ C, ∀ t ≥ 0, Real.exp (z*t) * (signed w ⬝ᵥ u.X t) ≤ C := by
  obtain ⟨C,hC⟩ := hz
  refine ⟨∑ j, w j * C, fun t ht => ?_⟩
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (u.signed_le hw.nonneg t ht))
    (Real.exp_pos _).le).trans
  rw [dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  by_cases hj : j ∈ b.scc v
  · exact mul_le_mul_of_nonneg_left (hC t ht j hj) (hw.nonneg j)
  · rw [hw.off j hj,zero_mul,zero_mul]

theorem weighted_ineq (hb : b.Valid) (htau : τ ≤ 1) (hw : b.Supported v w)
    {μ : ℝ} (hm : ∀ j ∈ b.scc v, μ * w j ≤ b.excess τ a w j) (t) (ht : 0 ≤ t) :
    μ * (w ⬝ᵥ u.X t) ≤ signed w ⬝ᵥ u.dX t + a * (signed w ⬝ᵥ u.X t) := by
  have h₁ : μ * (w ⬝ᵥ u.X t) ≤ (1-τ) * ((w ᵥ* b.influence) ⬝ᵥ u.X t) -
      (∑ j, w j * ((b.damping j + τ) * u.X t j)) + a * (signed w ⬝ᵥ u.X t) := by
    simp only [dotProduct,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j ∈ b.scc v
    · have h := mul_le_mul_of_nonneg_right (hm j hj) (u.nonneg t ht j)
      unfold Bounds.excess at h
      unfold signed
      linarith only [h]
    · have hpos : 0 ≤ (w ᵥ* b.influence) j := by
        rw [vecMul, dotProduct]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (hw.nonneg i) (hb.nonneg i j)
      simp only [signed,hw.off j hj,zero_mul,mul_zero,sub_zero,add_zero]
      exact mul_nonneg (sub_nonneg.mpr htau) (mul_nonneg hpos (u.nonneg t ht j))
  rw [← dotProduct_mulVec] at h₁
  refine h₁.trans (add_le_add_left ?_ _)
  simp only [dotProduct,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold signed
  by_cases hj : j ∈ b.scc v
  · linarith only [mul_le_mul_of_nonneg_left (u.inequality t ht j hj) (hw.nonneg j)]
  · simp [hw.off j hj]

theorem two_factors (hb : b.Valid) (htau : τ ≤ 1) (hw : b.StrictWeight v τ a w) :
    ∃ μ, 0 < μ ∧
      MonotoneOn (fun t => Real.exp ((a-μ)*t) * (signed w ⬝ᵥ u.X t)) (Ici 0) ∧
      MonotoneOn (fun t => Real.exp ((a+μ)*t) * (signed w ⬝ᵥ u.X t)) (Ici 0) := by
  obtain ⟨μ,hμ,hm⟩ := hw.margin
  have hd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun r => signed w ⬝ᵥ u.X r) (signed w ⬝ᵥ u.dX t) t :=
    fun t ht => HasDerivAt.fun_sum (A := fun j r => signed w j * u.X r j)
      (A' := fun j => signed w j * u.dX t j)
      fun j _ => (u.deriv t ht j).const_mul _
  refine ⟨μ,hμ,factor_mono (convex_Ici _) hd ?_,factor_mono (convex_Ici _) hd ?_⟩
  · intro t ht
    have h := (le_abs_self _).trans (u.signed_le hw.1.nonneg t ht)
    linarith only [u.weighted_ineq hb htau hw.1 hm t ht,mul_le_mul_of_nonneg_left h hμ.le]
  · intro t ht
    have h := (neg_le_abs _).trans (u.signed_le hw.1.nonneg t ht)
    linarith only [u.weighted_ineq hb htau hw.1 hm t ht,mul_le_mul_of_nonneg_left h hμ.le]

theorem signed_nonpos (hb : b.Valid) (htau : τ ≤ 1)
    (hw : b.StrictWeight v τ u.α w) (t) (ht : 0 ≤ t) : signed w ⬝ᵥ u.X t ≤ 0 := by
  obtain ⟨μ,hμ,hm,_⟩ := u.two_factors hb htau hw
  obtain ⟨z,hz,hz'⟩ := exists_lt_of_lt_csSup ⟨_,u.zero_mem⟩
    (sub_lt_self u.α hμ)
  obtain ⟨_,h⟩ := u.signed_bounded hw.1 hz
  exact nonpos_of_bounded_factor hm hz' h t ht

theorem impossible (hb : b.Valid) (htau : τ ≤ 1)
    (hw : b.StrictWeight v τ u.α w) : False := by
  obtain ⟨μ,hμ,_,hm⟩ := u.two_factors hb htau hw
  obtain ⟨η,hη,hw'⟩ := hw.perturb
  have aux (t) (ht : 0 ≤ t) : η * (w ⬝ᵥ u.X t) ≤ -(signed w ⬝ᵥ u.X t) := by
    have he : signed (fun j => (1+η*signV j)*w j) ⬝ᵥ u.X t =
        signed w ⬝ᵥ u.X t + η * (w ⬝ᵥ u.X t) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      rintro (a|i) _ <;> simp [signed] <;> ring
    have h := u.signed_nonpos hb htau hw' t ht
    rw [he] at h
    linarith only [h]
  let D := -(signed w ⬝ᵥ u.X 0)
  obtain ⟨C,hC⟩ := (Set.finite_range (fun i : b.scc v => D/(η*w i))).bddAbove
  have hr : u.α+μ ∈ u.rates := by
    refine ⟨C, fun t ht j hj => ?_⟩
    apply le_trans _ (hC (mem_range_self (⟨j,hj⟩ : b.scc v)))
    apply (le_div_iff₀ (mul_pos hη (hw.1.pos _ hj))).mpr
    have hle : w j * u.X t j ≤ w ⬝ᵥ u.X t := Finset.single_le_sum
      (f := fun i => w i * u.X t i)
      (fun i _ => mul_nonneg (hw.1.nonneg i) (u.nonneg t ht i)) (Finset.mem_univ j)
    have h₁ := (mul_le_mul_of_nonneg_left hle hη.le).trans (aux t ht)
    have h₂ := hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show t ∈ Ici (0 : ℝ) from ht) ht
    simp only [mul_zero, Real.exp_zero, one_mul] at h₂
    unfold D
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (Real.exp_pos ((u.α+μ)*t)).le]
  exact (not_le.mpr (lt_add_of_pos_right u.α hμ)) (le_csSup (u.rates_bdd hb htau) hr)

theorem exclude (hb : b.Valid) (hf : b.FailsAt v) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ IsEmpty (Tail b v τ) := by
  obtain ⟨τ,hτ,ht,hw⟩ := hb.robust_failure hf
  refine ⟨τ,hτ,ht,⟨fun u => ?_⟩⟩
  obtain ⟨w,hw'⟩ := hw _ (u.α_mem hb ht.le)
  exact u.impossible hb ht.le hw'

end Tail

end DirectedFastSlow

end
