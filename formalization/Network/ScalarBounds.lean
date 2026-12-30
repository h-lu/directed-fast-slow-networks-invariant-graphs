module

public import Network.ScalarField

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! The global scalar example meets Definition 1.1 at every displacement. -/

namespace Example

variable {p m : ℕ} {d : Data p m} {κ σ : ℝ}

theorem slowVal_ray {q : ℕ} [NeZero q] (y v : Lift (uniform p m q)) (t : ℝ) :
    slowVal (y + t • v) = slowVal y + t • slowVal v := rfl

theorem fastVal_ray {q : ℕ} [NeZero q] (j : Fin q) (y v : Fast (uniform p m q)) (t : ℝ) :
    fastVal j (y + t • v) = fastVal j y + t • fastVal j v := rfl

theorem scalarG_xderiv (d : Data p m) (κ : ℝ) (hs : 0 < σ) (x v : Fin p → ℝ)
    (z : Fin m → ℝ) (i) :
    HasDerivAt (fun t : ℝ => scalarG d κ σ (x + t • v) z i)
      (∑ a, phi' σ (x a) * v a * d.gain z i a) 0 := by
  simp only [scalarG_raw]
  refine HasDerivAt.const_add _ (HasDerivAt.fun_sum
    (A := fun a (t : ℝ) => phi σ ((x+t • v) a) * d.gain z i a - σ * (d.C a *ᵥ (z-ref d κ)) i)
    (A' := fun a => phi' σ (x a) * v a * d.gain z i a) fun a _ => ?_)
  have hx := hasDerivAt_pi.mp (ray_deriv x v) a
  have hh := (phi_deriv hs ((x + (0:ℝ) • v) a)).comp 0 hx
  simp only [zero_smul,add_zero] at hh
  exact (hh.mul_const _).sub_const _

theorem scalarG_zderiv (d : Data p m) (κ σ : ℝ) (x : Fin p → ℝ)
    (z w : Fin m → ℝ) (i) :
    HasDerivAt (fun t : ℝ => scalarG d κ σ x (z + t • w) i)
      (-d.loss.γ i * w i + (trans d σ x *ᵥ w) i) 0 := by
  unfold scalarG
  apply HasDerivAt.add_const
  apply HasDerivAt.fun_add
  · exact ((hasDerivAt_pi.mp (ray_deriv z w) i).sub_const _).const_mul _
  · simp only [mulVec_sub, mulVec_add, mulVec_smul]
    exact (hasDerivAt_pi.mp (ray_deriv (trans d σ x *ᵥ z) (trans d σ x *ᵥ w)) i).sub_const _

theorem scalar_Gx (d : Data p m) (κ : ℝ) (hs : 0 < σ) (I : Set (Fin p))
    (y : State (uniform p m 1)) (i a) (v : E 1) :
    Gx (scalarField d κ σ I) y i a v 0 =
      phi' σ (slowVal y.1 a) * v 0 * d.gain (fastVal 0 y.2) i a := by
  have h := get_deriv (ray_Gx ((scalarField_analytic d κ hs I).differentiable
    (by decide) y) i a v) 0
  simp only [scalarField_fast,Prod.fst_add,Prod.snd_add,Prod.smul_mk,
    smul_zero,add_zero,slowVal_ray,slowVal_single] at h
  rw [h.unique (scalarG_xderiv d κ hs (slowVal y.1) (Pi.single a (v 0)) (fastVal 0 y.2) i), Finset.sum_eq_single a]
  · rw [Pi.single_eq_same]
  · intro c _ hc
    rw [Pi.single_eq_of_ne hc,mul_zero,zero_mul]
  · simp

theorem scalar_Gz (d : Data p m) (κ : ℝ) (hs : 0 < σ) (I : Set (Fin p))
    (y : State (uniform p m 1)) (i j) (v : E 1) :
    Gz (scalarField d κ σ I) y i j v 0 =
      -d.loss.γ i * (Pi.single j (v 0) : Fin m → ℝ) i +
      trans d σ (slowVal y.1) i j * v 0 := by
  have h := get_deriv (ray_Gz ((scalarField_analytic d κ hs I).differentiable
    (by decide) y) i j v) 0
  simp only [scalarField_fast,Prod.fst_add,Prod.snd_add,Prod.smul_mk,
    smul_zero,add_zero,fastVal_ray,fastVal_single] at h
  rw [h.unique (scalarG_zderiv d κ σ (slowVal y.1) (fastVal 0 y.2) (Pi.single j (v 0)) i),mulVec_single]
  rfl

theorem gain_abs (hd : d.Valid) (z : Fast (uniform p m 1)) (i a) :
    |d.gain (fastVal 0 z) i a| ≤ d.gain (lengths z) i a := by
  have hu := mul_nonneg hd.2.1.le (hd.2.2.2.2.2.2.1 i a)
  unfold Data.gain
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg hu]
  apply add_le_add_right
  simp only [mulVec,dotProduct]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul,abs_of_nonneg (hd.2.2.2.2.2.2.2.1 a i j),lengths,norm_one]
  exact le_rfl

theorem scalarField_bounds (hd : d.Valid) (hs : ScalarSize d κ σ) (I : Set (Fin p))
    (y : State (uniform p m 1)) :
    DerivativeBounds d.loss d.L d.P (d.gain (lengths y.2)) (scalarField d κ σ I) y := by
  refine ⟨fun i v => ?_,fun i j hj => ?_,fun i a => ?_,
    (scalarField_slow _ _ _ _).bounds hs.small hd
      ((scalarField_analytic _ _ hs.small.1 _).differentiable (by decide) y)⟩
  · rw [inner_one,scalar_Gz d κ hs.small.1,Pi.single_eq_same,norm_one,sq_abs]
    have h := (trans_diag hd hs (slowVal y.1) i).2
    linarith only [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (v 0))]
  · apply ContinuousLinearMap.opNorm_le_bound _ (hd.1.2.1 i j)
    intro v
    rw [norm_one,scalar_Gz d κ hs.small.1,Pi.single_eq_of_ne hj.symm,mul_zero,zero_add,
      abs_mul,abs_of_nonneg (trans_off hd hs _ hj.symm).2,norm_one]
    exact mul_le_mul_of_nonneg_right (trans_range hd hs _ i j).2 (abs_nonneg _)
  · have h := gain_abs hd y.2 i a
    apply ContinuousLinearMap.opNorm_le_bound _ ((abs_nonneg _).trans h)
    intro v
    rw [norm_one,scalar_Gx d κ hs.small.1,abs_mul,abs_mul,norm_one,mul_comm _ |d.gain _ _ _|]
    exact mul_le_mul h (mul_le_of_le_one_left (abs_nonneg _) (phi'_abs hs.small.1 _))
      (by positivity) ((abs_nonneg _).trans h)

theorem scalar_global [NeZero m] (hd : d.Valid) (hs : ScalarSize d κ σ) (I : Set (Fin p)) :
    d.GlobalAnalytic (scalarField d κ σ I) :=
  ⟨(scalarField_analytic d κ hs.small.1 I).analyticOnNhd,
    scalarField_forcing hd hs I, scalarField_bounds hd hs I⟩

end Example

theorem Data.GlobalAnalytic.admissible {p m : ℕ} {n : Dims p m} {d : Data p m} {f : Field n}
    (hf : d.GlobalAnalytic f) : d.Admissible f :=
  ⟨⟨univ,isOpen_univ,subset_univ _,hf.1.contDiffOn uniqueDiffOn_univ⟩,hf.2.1,
    fun y _ => hf.2.2 y⟩

end DirectedFastSlow

end
