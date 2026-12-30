module

public import Network.PlanarLimit

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Equality on the all-ones vector forces saturation on each column.
The full graph derivative follows by linearity. -/

namespace Example

variable {p m : ℕ} {ψ : Graph (uniform p m 2)} {S : Matrix (Fin m) (Fin p) ℝ}

def imag (p : ℕ) (w : Fin m → ℝ) : Fast (uniform p m 2) := fun i => !₂[0,w i]

@[simp] theorem imag_fst (p : ℕ) (w : Fin m → ℝ) (i) : imag p w i 0 = 0 := rfl
@[simp] theorem imag_snd (p : ℕ) (w : Fin m → ℝ) (i) : imag p w i 1 = w i := rfl
@[simp] theorem real_imag (p : ℕ) (w : Fin m → ℝ) : fastVal 0 (imag p w) = 0 := rfl
@[simp] theorem im_imag (p : ℕ) (w : Fin m → ℝ) : fastVal 1 (imag p w) = w := rfl

theorem lengths_imag (p) {w : Fin m → ℝ} (hw : 0 ≤ w) : lengths (imag p w) = w := by
  funext i
  refine (sq_eq_sq₀ (norm_nonneg _) (hw i)).mp ?_
  simp [plane_sq]

theorem plane_eq_imag {z : Fast (uniform p m 2)} {w : Fin m → ℝ}
    (h0 : fastVal 0 z = 0) (h1 : fastVal 1 z = w) : z = imag p w := by
  funext i
  ext k
  fin_cases k
  · exact congrFun h0 i
  · exact congrFun h1 i

def unitSlow (m : ℕ) (a : Fin p) : Lift (uniform p m 2) := Pi.single a (pack 1)

theorem unitSlow_size (m : ℕ) (a : Fin p) : slowSize (unitSlow m a) = Pi.single a 1 := by
  funext j
  by_cases hj : j = a
  · subst j
    simp [unitSlow,slowSize]
  · simp [unitSlow,slowSize,Pi.single_eq_of_ne hj]

theorem unitSlow_sum (m : ℕ) (v : Fin p → ℝ) :
    ∑ a, v a • unitSlow m a = ofSlow m 2 v := by
  simp only [unitSlow,← Pi.single_smul,Finset.univ_sum_single]
  ext i k
  simp [ofSlow]

theorem unitSlow_one (p m : ℕ) : ∑ a : Fin p, unitSlow m a = ofSlow m 2 1 := by
  simpa only [Pi.one_apply,one_smul] using unitSlow_sum m (1 : Fin p → ℝ)

theorem plane_slope (hc : GraphC1 ψ) (hl : LiftSlope S ψ)
    (he : S *ᵥ 1 ≤ fastVal 1 (slopeMap ψ 0 (ofSlow m 2 1))) (v : Fin p → ℝ) :
    slopeMap ψ 0 (ofSlow m 2 v) = imag p (S *ᵥ v) := by
  let L := slopeMap ψ 0
  let D := fun i a => L (unitSlow m a) i
  have hnorm (i a) : ‖D i a‖ ≤ S i a := by
    have h := hl.deriv hc 0 (unitSlow m a) i
    rw [unitSlow_size,mulVec_single_one] at h
    exact h
  have h1 (i a) : D i a 1 = S i a := by
    have hle (j) (_ : j ∈ Finset.univ) : D i j 1 ≤ S i j :=
      (le_abs_self _).trans ((PiLp.norm_apply_le _ _).trans (hnorm i j))
    have hge := he i
    rw [← unitSlow_one,map_sum,fastVal,Finset.sum_apply,sum_get,mulVec,dotProduct] at hge
    simp only [Pi.one_apply,mul_one] at hge
    exact (Finset.sum_eq_sum_iff_of_le hle).mp
      ((Finset.sum_le_sum hle).antisymm hge) a (Finset.mem_univ a)
  have h0 (i a) : D i a 0 = 0 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hnorm i a) 2
    rw [plane_sq,h1] at hsq
    apply sq_eq_zero_iff.mp
    linarith only [hsq,sq_nonneg (D i a 0)]
  change L _ = _
  rw [← unitSlow_sum,map_sum]
  apply plane_eq_imag
  · funext i
    simp only [fastVal,Finset.sum_apply,sum_get,map_smul,Pi.smul_apply,PiLp.smul_apply]
    exact Finset.sum_eq_zero (fun a _ => by rw [show L _ i 0 = 0 from h0 i a,smul_zero])
  · funext i
    simp only [fastVal,Finset.sum_apply,sum_get,map_smul,Pi.smul_apply,PiLp.smul_apply,
      smul_eq_mul,mulVec,dotProduct]
    exact Finset.sum_congr rfl (fun a _ => by rw [show L _ i 1 = _ from h1 i a,mul_comm])

theorem phase_sharp (hc : GraphC1 ψ)
    (he : ∀ v, slopeMap ψ 0 (ofSlow m 2 v) = imag p (S *ᵥ v)) (hs : Nonneg S)
    (v : Fin p → ℝ) (hv : 0 ≤ v) :
    Tendsto (fun δ : ℝ => δ⁻¹ • lengths (ψ (phaseStep m v δ) - ψ 0))
      (𝓝[>] 0) (𝓝 (S *ᵥ v)) := by
  have h := (cont_lengths.tendsto _).comp (hc.ray_limit 0 (ofSlow m 2 v))
  simp only [he,lengths_imag _ (mulVec_nonneg hs hv),zero_add,wrap_step,wrap_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  change 0 < δ at hδ
  simp only [Function.comp_apply,lengths_smul,abs_of_pos (inv_pos.mpr hδ)]

end Example

end DirectedFastSlow

end
