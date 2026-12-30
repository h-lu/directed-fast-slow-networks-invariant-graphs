module

public import Network.EndpointEnergy

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Growth conditions on actual or linearized histories, expressed by
the same coordinate rates as for pairs of trajectories. -/

variable {p m : ℕ} {n : Dims p m} {b : Bounds p m}

theorem sizes_smul (c : ℝ) (u : State n) :
    sizes (c • u) = |c| • sizes u := by
  funext j
  cases j with
  | inl a => exact norm_smul c (u.1 a)
  | inr i => exact norm_smul c (u.2 i)

theorem sizes_add (u v : State n) : sizes (u+v) ≤ sizes u + sizes v := by
  rintro (a|i) <;> exact norm_add_le _ _

theorem cont_sizes : Continuous (sizes (n := n)) := by
  apply continuous_pi
  rintro (a|i)
  · exact ((continuous_apply a).comp continuous_fst).norm
  · exact ((continuous_apply i).comp continuous_snd).norm

namespace Bounds

variable {V U : ℝ → State n} {v : Vertex p m} {r y : ℝ}

def Controlled (b : Bounds p m) (V : ℝ → State n) :=
  ∀ j r, b.Grows j r → ∃ C, ∀ t ≥ 0, sizes (V t) j ≤ C * Real.exp (r*t)

theorem Controlled.zero (b : Bounds p m) : b.Controlled (fun _ => (0 : State n)) := by
  rintro (a|i) r _ <;> exact ⟨0,fun t _ => by simp [sizes,slowSize,lengths]⟩

theorem Controlled.smul (h : b.Controlled V) (c : ℝ) : b.Controlled (fun t => c • V t) := by
  intro j r hr
  obtain ⟨C,hC⟩ := h j r hr
  refine ⟨|c| * C,fun t ht => ?_⟩
  rw [sizes_smul,Pi.smul_apply,smul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC _ ht) (abs_nonneg _)

theorem Controlled.add (h : b.Controlled V) (g : b.Controlled U) :
    b.Controlled (fun t => V t + U t) := by
  intro j r hr
  obtain ⟨C,hC⟩ := h j r hr
  obtain ⟨D,hD⟩ := g j r hr
  refine ⟨C+D,fun t ht => ?_⟩
  rw [add_mul]
  exact (sizes_add _ _ j).trans (add_le_add (hC t ht) (hD t ht))

theorem Controlled.sub (h : b.Controlled V) (g : b.Controlled U) :
    b.Controlled (fun t => V t - U t) := by
  simpa only [neg_smul,one_smul,sub_eq_add_neg] using h.add (g.smul (-1))

theorem Controlled.energy_le (h : b.Controlled V) (hg : ∀ j ∈ b.scc v, b.Grows j r)
    {u : b.scc v → ℝ} (hu : 0 ≤ u) (y : ℝ) :
    ∃ C, ∀ t ≥ 0, Real.exp (-y*t) * b.energy v u (sizes (V t)) ≤ C * Real.exp (-(y-r)*t) := by
  choose c hc using fun j : b.scc v => h j.val r (hg _ j.property)
  refine ⟨∑ j, u j * c j,fun t ht => ?_⟩
  rw [energy,dotProduct,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have hle : b.signPart v u j * b.portion v (sizes (V t)) j ≤
      u j * (c j * Real.exp (r*t)) := by
    have hn : signV j.val ≤ 1 := by cases j.val <;> simp [signV]
    exact mul_le_mul (mul_le_of_le_one_right (hu j) hn) (hc j t ht)
      (sizes_nonneg (V t) j) (hu j)
  refine (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans_eq ?_
  rw [show -(y-r)*t = -y*t+r*t by ring,Real.exp_add]
  ring

theorem energy_pos {u : b.scc v → ℝ} (hu : ∀ j, 0 < u j) {x : State n} (hx : x.1 = 0)
    {i} (hi : Sum.inr i ∈ b.scc v) (hp : 0 < sizes x (.inr i)) :
    0 < b.energy v u (sizes x) := by
  have h (j : b.scc v) : 0 ≤ b.signPart v u j * b.portion v (sizes x) j := by
    rcases j with ⟨a|k,hj⟩
    · simp [signPart,portion,sizes,slowSize,hx]
    · exact mul_nonneg (mul_pos (hu _) zero_lt_one).le (sizes_nonneg x _)
  exact Finset.sum_pos' (fun j _ => h j)
    ⟨⟨.inr i,hi⟩,Finset.mem_univ _,mul_pos (mul_pos (hu _) zero_lt_one) hp⟩

theorem initial_fast [NeZero m] (hb : b.Valid) (ht : b.IterBounded)
    {dV : ℝ → State n} (hd : ∀ t ≥ 0, HasDerivAt V (dV t) t)
    (hp : b.Pairing V dV) (hC : b.Controlled V) (h₀ : b.EarlierZero v V)
    (hx : (V 0).1 = 0) {i} (hi : Sum.inr i ∈ b.scc v) : sizes (V 0) (.inr i) = 0 := by
  obtain ⟨g⟩ := hb.growth_choice ht ⟨i,hi⟩
  let w := b.portion v g.z
  have hw (j : b.scc v) : 0 < w j := g.fast.pos _ j.property
  have hn : 0 ≤ w := fun j => (hw j).le
  have hy := g.fast.pos_rate hb
  have he : w ᵥ* b.W v g.y = 0 := g.fast.null
  apply le_antisymm _ (sizes_nonneg _ _)
  by_contra! hpos
  have hE := energy_pos hw hx hi hpos
  rcases g.le.eq_or_lt with h|h
  · obtain ⟨x,hX⟩ := g.critical h
    obtain ⟨u,hu,hu'⟩ := critical_weight hb hX g.fast
    obtain ⟨C,hC'⟩ := hC.energy_le g.grows hu g.y
    let A := b.energy v u (sizes (V 0))
    let T := max 0 ((C - A) / b.energy v w (sizes (V 0)) + 1)
    have hT : 0 ≤ T := le_max_left _ _
    have hle := (endpoint_energy hb h₀ hp hd hT hy hu hn hu' he).trans (hC' T hT)
    rw [h,sub_self,neg_zero,zero_mul,Real.exp_zero,mul_one] at hle
    have hl : C - A < T * b.energy v w (sizes (V 0)) :=
      (div_lt_iff₀ hE).mp ((lt_add_one _).trans_le (le_max_right _ _))
    unfold A at hl
    linarith only [hl,hle]
  · obtain ⟨C,hC'⟩ := hC.energy_le g.grows hn g.y
    refine hE.not_ge (ge_of_tendsto (exp_decay C (sub_pos.mpr h)) ?_)
    filter_upwards [eventually_ge_atTop 0] with T hT
    have hz : w ᵥ* b.W v g.y = -b.signPart v 0 := by
      rw [he]
      ext
      simp [signPart]
    have hle := (endpoint_energy hb h₀ hp hd hT hy hn le_rfl hz (zero_vecMul _)).trans
      (hC' T hT)
    have h0 : b.energy v 0 (sizes (V 0)) = 0 := by simp [energy,signPart,dotProduct]
    rwa [h0,mul_zero,add_zero] at hle

end Bounds

end DirectedFastSlow

end
