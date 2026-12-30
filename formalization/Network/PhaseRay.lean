module

public import Network.PlanarLinear
public import Network.Vertical

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Perturbations on the slow torus. Only an anchored Lipschitz bound
is used to obtain the subsequence of tangent vectors. -/

namespace Example

variable {p m : ℕ} {v : Fin p → ℝ} {ψ : Graph (uniform p m 2)}

theorem wrap_step (m) (v : Fin p → ℝ) (δ : ℝ) :
    wrap (δ • ofSlow m 2 v) = phaseStep m v δ := rfl

theorem zero_distances {n : Dims p m} (a : Phase n) : distances 0 a = distances a 0 := by
  funext i
  simp only [distances,Pi.zero_apply,dist_comm (0 : AddCircle (2 * Real.pi))]

local instance : Fact (0 < 2 * Real.pi) := ⟨period_pos⟩

theorem small_step (m) (hv : 0 ≤ v) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), distances (phaseStep m v δ) 0 = δ • v := by
  have h (a) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), |δ * v a| ≤ |2 * Real.pi| / 2 := by
    have hc : Continuous (fun δ : ℝ => |δ * v a|) := by fun_prop
    exact hc.continuousWithinAt.tendsto.eventually
      (ge_mem_nhds (by simpa using half_pos (abs_pos.mpr period_pos.ne')))
  filter_upwards [eventually_all.mpr h,self_mem_nhdsWithin] with δ hδ hd
  change 0 < δ at hd
  funext a
  change Real.sqrt (∑ _ : Fin 1, dist ((δ * v a : ℝ) : AddCircle (2 * Real.pi)) 0 ^ 2) = δ * v a
  simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,one_smul,dist_zero_right,
    (AddCircle.norm_coe_eq_abs_iff _ period_pos.ne').mpr (hδ a)]
  rw [Real.sqrt_sq (abs_nonneg _),abs_of_nonneg (mul_nonneg hd.le (hv a))]

theorem step_limit (m) (hv : 0 ≤ v) :
    Tendsto (fun δ : ℝ => δ⁻¹ • distances (phaseStep m v δ) 0) (𝓝[>] 0) (𝓝 v) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [small_step m hv,self_mem_nhdsWithin] with δ he hd
  change 0 < δ at hd
  rw [he,inv_smul_smul₀ hd.ne']

def tangentRatio (ψ : Graph (uniform p m 2)) (δ : ℝ) :=
  δ⁻¹ • (ψ (phaseStep m 1 δ) - ψ 0)

theorem bounded_ratio (h : ¬NotLipAt ψ 0) :
    ∃ M, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖tangentRatio ψ δ‖ ≤ M := by
  unfold NotLipAt at h
  push Not at h
  obtain ⟨K,_,r,hr,h⟩ := h
  refine ⟨K * ‖(1 : Fin p → ℝ)‖,?_⟩
  have hv : 0 ≤ (1 : Fin p → ℝ) := zero_le_one
  have ht : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖δ • (1 : Fin p → ℝ)‖ < r := by
    have hc : Continuous (fun δ : ℝ => ‖δ • (1 : Fin p → ℝ)‖) := by fun_prop
    exact hc.continuousWithinAt.tendsto.eventually (gt_mem_nhds (by simpa))
  filter_upwards [small_step m hv,ht,self_mem_nhdsWithin] with δ he ht hδ
  change 0 < δ at hδ
  have he' := (zero_distances _).trans he
  have hl := h (phaseStep m 1 δ) (he' ▸ ht)
  erw [he',norm_lengths,norm_sub_rev,norm_smul,Real.norm_of_nonneg hδ.le,mul_left_comm K δ] at hl
  rw [tangentRatio,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
  exact (inv_mul_le_iff₀ hδ).mpr hl

theorem tangent_subseq (h : ¬NotLipAt ψ 0) :
    ∃ (δ : ℕ → ℝ) (z : Fast (uniform p m 2)), Tendsto δ atTop (𝓝[>] 0) ∧
      Tendsto (tangentRatio ψ ∘ δ) atTop (𝓝 z) := by
  obtain ⟨M,hM⟩ := bounded_ratio h
  obtain ⟨δ,hδ,hl⟩ := exists_seq_forall_of_frequently hM.frequently
  have hmem (i : ℕ) : tangentRatio ψ (δ i) ∈ Metric.closedBall 0 M := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hl i
  obtain ⟨z,_,φ,hφ,hz⟩ := (isCompact_closedBall _ _).tendsto_subseq
    (x := tangentRatio ψ ∘ δ) hmem
  exact ⟨δ ∘ φ,z,hδ.comp hφ.tendsto_atTop,hz⟩

theorem tangent_deriv_limit (hc : GraphC1 ψ) :
    Tendsto (tangentRatio ψ) (𝓝[>] 0) (𝓝 (slopeMap ψ 0 (ofSlow m 2 1))) := by
  unfold tangentRatio
  simpa only [zero_add,wrap_zero,wrap_step] using hc.ray_limit 0 (ofSlow m 2 1)

end Example

end DirectedFastSlow

end
