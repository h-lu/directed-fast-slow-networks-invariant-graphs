module

public import Network.PlanarField
public import Network.ScalarBounds

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Displacement-dependent bounds in the full ambient space, for the
planar example. All operator norms are taken in the actual Euclidean blocks. -/

namespace Example

variable {p m : ℕ} {d : Data p m} {σ : ℝ}

theorem plane_Gz (d : Data p m) (hs : 0 < σ) (y : State (uniform p m 2))
    (i j : Fin m) (v : E 2) :
    Gz (planeField d σ) y i j v = (-d.loss.γ i) • (Pi.single j v : Fin m → E 2) i +
      spin (d.loss.B i j) (phaseSum σ (edge d i j) (slowVal y.1)) v := by
  have h := (ray_Gz ((plane_analytic d hs).differentiable (by decide) y) i j v).unique
    (plane_ray d hs y (0,Pi.single j v) i)
  rw [h]
  simp only [planeDiff,slowVal_zero,spinDiff,phaseDiff,Pi.zero_apply,mul_zero,
    Finset.sum_const_zero,zero_smul,add_zero,spin_zero,smul_zero]
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk,spin_zero]
  · simp

theorem phaseDiff_single (σ : ℝ) (c x : Fin p → ℝ) (a) (u : ℝ) :
    phaseDiff σ c x (Pi.single a u) = c a * (phi' σ (x a) * u) := by
  rw [phaseDiff,Finset.sum_eq_single a]
  · rw [Pi.single_eq_same]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi,mul_zero,mul_zero]
  · simp

theorem spinDiff_norm (hs : 0 < σ) (b : ℝ) {c : Fin p → ℝ} (x : Fin p → ℝ)
    (a) (hc : 0 ≤ c a) (v : E 1) (z : E 2) :
    ‖spinDiff b σ c x (Pi.single a (v 0)) z 0‖ ≤ c a * ‖z‖ * ‖v‖ := by
  rw [spinDiff,spin_zero,zero_add,norm_smul,norm_J,norm_rot,phaseDiff_single,
    Real.norm_eq_abs,abs_mul,abs_of_nonneg hc,abs_mul,norm_one,mul_right_comm (c a) ‖z‖]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (abs_nonneg _) (phi'_abs hs _)) hc) (norm_nonneg _)

theorem plane_Gx (hd : d.Valid) (hs : 0 < σ) (y : State (uniform p m 2))
    (i : Fin m) (a : Fin p) :
    ‖Gx (planeField d σ) y i a‖ ≤ d.gain (lengths y.2) i a := by
  have hC := hd.2.2.2.2.2.2.2.1 a
  have hu := hd.2.2.2.2.2.2.1 i a
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (mul_nonneg hd.2.1.le hu)
    (mulVec_nonneg hC (show 0 ≤ lengths y.2 from fun j => norm_nonneg _) i))
  intro v
  have h := (ray_Gx ((plane_analytic d hs).differentiable (by decide) y) i a v).unique
    (plane_ray d hs y (Pi.single a v,0) i)
  rw [h,planeDiff,slowVal_single]
  simp only [Pi.zero_apply,smul_zero,zero_add]
  apply (norm_add_le _ _).trans
  rw [add_comm (d.ε * _),add_mul,mulVec,dotProduct,Finset.sum_mul]
  apply add_le_add
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
      spinDiff_norm hs _ (c := edge d i j) _ a (hC i j) v _)
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd.2.1,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hd.2.1.le
    simpa only [norm_axis,mul_one] using spinDiff_norm hs (d.f i) (c := d.u i)
      (slowVal y.1) a hu v axis

theorem plane_bounds (hd : d.Valid) (hs : Small d σ) (y : State (uniform p m 2)) :
    DerivativeBounds d.loss d.L d.P (d.gain (lengths y.2)) (planeField d σ) y := by
  refine ⟨fun i v => ?_,fun i j hj => ?_,plane_Gx hd hs.1 y,
    (plane_slow d σ).bounds hs hd ((plane_analytic d hs.1).differentiable (by decide) y)⟩
  · rw [plane_Gz d hs.1,Pi.single_eq_same,hd.1.2.2.1 i,spin,ite_eq_left rfl,
      inner_add_right,real_inner_smul_right,real_inner_smul_right,J_inner,mul_zero,add_zero,
      real_inner_self_eq_norm_sq]
  · apply ContinuousLinearMap.opNorm_le_bound _ (hd.1.2.1 i j)
    intro v
    rw [plane_Gz d hs.1,Pi.single_eq_of_ne hj.symm,smul_zero,zero_add]
    by_cases hb : d.loss.B i j = 0
    · have hc : edge d i j = 0 := funext fun a => hd.2.2.2.2.2.2.2.2 a i j hj.symm hb
      simp [hc,phaseSum,hb]
    · rw [spin,ite_eq_right hb,norm_smul,norm_rot,Real.norm_eq_abs,abs_of_nonneg (hd.1.2.1 i j)]

theorem plane_global (hd : d.Valid) (hs : Small d σ) : d.GlobalAnalytic (planeField d σ) :=
  ⟨(plane_analytic d hs.1).analyticOnNhd,plane_forcing hd σ,plane_bounds hd hs⟩

theorem plane_member (hd : d.Valid) (hs : Small d σ) : d.AnalyticMember (planeField d σ) :=
  ⟨(plane_global hd hs).admissible,(plane_global hd hs).1.mono (subset_univ _)⟩

end Example

end DirectedFastSlow

end
