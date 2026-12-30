module

public import Network.LocalEnergy

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Transport the nonnegative weight u + (T-t) w over [0,T].
For the critical pair its derivative cancels the extra signed term.
The constant-weight case is obtained with w = 0. -/

namespace Bounds

variable {p m : ℕ} {n : Dims p m} {b : Bounds p m} {v : Vertex p m} {T y δ : ℝ}
  {V dV : ℝ → State n} {u w : b.scc v → ℝ}

theorem shifted_factor {g g' : ℝ → ℝ} {C : ℝ} (hy : 0 < y) (hT : 0 ≤ T)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt g (g' t) t)
    (hle : ∀ t ∈ Icc 0 T, y * g t - C ≤ g' t) :
    g 0 - C/y ≤ Real.exp (-y*T) * (g T - C/y) := by
  have hm := factor_mono (convex_Icc 0 T) (a := -y)
    (g := fun t => g t - C/y) (g' := g')
    (fun t ht => (hd t ht).sub_const _) (fun t ht => by
      linarith only [hle t ht,mul_div_cancel₀ C hy.ne'])
  simpa using hm (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT

theorem smooth_energy (hb : b.Valid) (h₀ : b.EarlierZero v V) (hp : b.Pairing V dV)
    (hd : ∀ t ≥ 0, HasDerivAt V (dV t) t) (hT : 0 ≤ T) (hδ : 0 < δ)
    (hy : 0 < y) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (he : u ᵥ* b.W v y = -b.signPart v w) (hf : w ᵥ* b.W v y = 0) :
    let C := u ⬝ᵥ b.portion v b.cost + T * (w ⬝ᵥ b.portion v b.cost)
    b.energy v u (smoothSizes δ (V 0)) + T * b.energy v w (smoothSizes δ (V 0)) - δ*C/y ≤
      Real.exp (-y*T) * (b.energy v u (smoothSizes δ (V T)) - δ*C/y) := by
  intro C
  let X := fun t => smoothSizes δ (V t)
  let dX := fun t => smoothRates δ (V t) (dV t)
  let g := fun t => b.energy v u (X t) + (T-t) * b.energy v w (X t)
  let g' := fun t => b.energy v u (dX t) +
    (-1 * b.energy v w (X t) + (T-t) * b.energy v w (dX t))
  have hg (t) (ht : t ∈ Icc 0 T) : HasDerivAt g (g' t) t :=
    (b.energy_deriv v u hδ (hd t ht.1)).fun_add
      (((hasDerivAt_id' t).const_sub T).fun_mul (b.energy_deriv v w hδ (hd t ht.1)))
  have hc : 0 ≤ w ⬝ᵥ b.portion v b.cost :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hb.cost_nn _)
  have hle (t) (ht : t ∈ Icc 0 T) : y * g t - δ*C ≤ g' t := by
    have h₁ := energy_ineq hb h₀ hp ht.1 hδ y hu
    have h₂ := energy_ineq hb h₀ hp ht.1 hδ y hw
    rw [he,neg_dotProduct] at h₁
    rw [hf,zero_dotProduct,sub_zero] at h₂
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr ht.2)
    have h₄ := mul_nonneg (mul_nonneg ht.1 hδ.le) hc
    unfold g g' X dX C
    unfold energy at *
    linarith only [h₁,h₃,h₄]
  simpa [g,X] using shifted_factor hy hT hg hle

theorem endpoint_energy (hb : b.Valid) (h₀ : b.EarlierZero v V) (hp : b.Pairing V dV)
    (hd : ∀ t ≥ 0, HasDerivAt V (dV t) t) (hT : 0 ≤ T)
    (hy : 0 < y) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (he : u ᵥ* b.W v y = -b.signPart v w) (hf : w ᵥ* b.W v y = 0) :
    b.energy v u (sizes (V 0)) + T * b.energy v w (sizes (V 0)) ≤
      Real.exp (-y*T) * b.energy v u (sizes (V T)) := by
  let C := u ⬝ᵥ b.portion v b.cost + T * (w ⬝ᵥ b.portion v b.cost)
  have h₁ := ((b.energy_cont v u).tendsto _).comp (smooth_at_zero (V 0))
  have h₂ := ((b.energy_cont v w).tendsto _).comp (smooth_at_zero (V 0))
  have h₃ := ((b.energy_cont v u).tendsto _).comp (smooth_at_zero (V T))
  have h₄ : Tendsto (fun δ : ℝ => δ*C/y) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ => δ*C/y) := by fun_prop
    simpa using hc.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  have hlim := le_of_tendsto_of_tendsto ((h₁.add (h₂.const_mul T)).sub h₄)
    ((h₃.sub h₄).const_mul (Real.exp (-y*T))) (by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact smooth_energy hb h₀ hp hd hT hδ hy hu hw he hf)
  simpa using hlim

end Bounds

end DirectedFastSlow

end
