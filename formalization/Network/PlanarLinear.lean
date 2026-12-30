module

public import Network.PlanarRest
public import Network.PositiveVariation

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Exact linearization of the lifted planar field at its equilibrium. -/

namespace Example

variable {p m : ℕ} {d : Data p m} {σ : ℝ}

theorem drive_linear (d : Data p m) (hs : 0 < σ) (v : Fin p → ℝ) (w : Fin m → ℝ) (a) :
    d.ε * driveDiff d σ univ 0 0 v w a =
      -((d.bounds.A *ᵥ v) a + (d.bounds.U *ᵥ w) a) := by
  simp only [driveDiff,mem_univ,ite_true,Pi.zero_apply,H'_zero,mul_one,gate'_zero,
    zero_mul,add_zero,gate_zero,one_mul,inputDiff,phi'_zero hs,sat'_zero hs,
    Data.bounds,smul_mulVec,Pi.smul_apply,smul_eq_mul,diag_offL]
  rw [mul_neg,← add_assoc,mul_add]
  rfl

theorem angular_linear (d : Data p m) (hs : 0 < σ) (v : Fin p → ℝ) (i) :
    (∑ j, phaseDiff σ (edge d i j) 0 v * d.radii j) + d.ε * phaseDiff σ (d.u i) 0 v =
      (d.bounds.V *ᵥ v) i := by
  rw [Data.bounds,smul_mulVec,Pi.smul_apply,smul_eq_mul,Data.K,mulVec,dotProduct]
  simp only [phaseDiff,Pi.zero_apply,phi'_zero hs,one_mul,of_apply,add_mul,Finset.sum_add_distrib]
  rw [mul_add,add_comm]
  apply congrArg
  simp only [edge,Finset.sum_mul,mulVec,dotProduct]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin m)) (t := Finset.univ (α := Fin p)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Data.radii,Pi.smul_apply,smul_eq_mul]
  ring

theorem plane_linear_re (d : Data p m) (σ : ℝ) (v : Fin p → ℝ) (w : Fast (uniform p m 2)) (i) :
    planeDiff d σ 0 (zStar d) v w i 0 = -(d.loss.D *ᵥ fastVal 0 w) i := by
  rw [Loss.D_mulVec]
  simp [planeDiff,spinDiff,mulVec,dotProduct,fastVal]
  ring

theorem plane_linear_im (d : Data p m) (hs : 0 < σ) (v : Fin p → ℝ)
    (w : Fast (uniform p m 2)) (i) :
    planeDiff d σ 0 (zStar d) v w i 1 =
      (d.bounds.V *ᵥ v) i - (d.loss.D *ᵥ fastVal 1 w) i := by
  rw [Loss.D_mulVec,← angular_linear d hs]
  simp [planeDiff,spinDiff,mulVec,dotProduct,fastVal,Finset.sum_add_distrib]
  ring

variable [NeZero m]

theorem origin_ray (hd : d.Valid) (e : Extension d.ε (planeField d σ) (d.product _))
    (v : State (uniform p m 2)) :
    HasDerivAt (fun t : ℝ => velocity d.ε (planeField d σ) (origin d + t • v))
      (fderiv ℝ (lifted e.g) (origin d) v) 0 := by
  have ht : Tendsto (fun t : ℝ => origin d + t • v) (𝓝 0) (𝓝 (origin d)) := by
    simpa using (ray_deriv (origin d) v).continuousAt.tendsto
  exact (ray_fderiv (e.smooth.differentiable one_ne_zero (origin d)) v).congr_of_eventuallyEq
    ((e.near _ (show origin d ∈ tube (d.product _) from zStar_mem hd)).symm.comp_tendsto ht)

theorem origin_slow (hd : d.Valid) (hs : 0 < σ)
    (e : Extension d.ε (planeField d σ) (d.product _)) (v : State (uniform p m 2)) :
    slowVal (fderiv ℝ (lifted e.g) (origin d) v).1 =
      -(d.bounds.A *ᵥ slowVal v.1 + d.bounds.U *ᵥ fastVal 1 v.2) := by
  funext a
  have h := ((plane_slow d σ).ray hs (origin d) v a).const_mul d.ε
  simp only [origin,slowVal_zero,zStar_im,sub_zero,drive_linear d hs] at h
  exact (slow_deriv (origin_ray hd e v) a).unique h

theorem origin_real (hd : d.Valid) (hs : 0 < σ)
    (e : Extension d.ε (planeField d σ) (d.product _)) (v : State (uniform p m 2)) :
    fastVal 0 (fderiv ℝ (lifted e.g) (origin d) v).2 = -(d.loss.D *ᵥ fastVal 0 v.2) := by
  funext i
  have h := get_deriv (plane_ray d hs (origin d) v i) 0
  simp only [origin,slowVal_zero,plane_linear_re] at h
  exact (fast_deriv (origin_ray hd e v) 0 i).unique h

theorem origin_im (hd : d.Valid) (hs : 0 < σ)
    (e : Extension d.ε (planeField d σ) (d.product _)) (v : State (uniform p m 2)) :
    fastVal 1 (fderiv ℝ (lifted e.g) (origin d) v).2 =
      d.bounds.V *ᵥ slowVal v.1 - d.loss.D *ᵥ fastVal 1 v.2 := by
  funext i
  have h := get_deriv (plane_ray d hs (origin d) v i) 1
  simp only [origin,slowVal_zero,plane_linear_im d hs] at h
  exact (fast_deriv (origin_ray hd e v) 1 i).unique h

end Example

end DirectedFastSlow

end
