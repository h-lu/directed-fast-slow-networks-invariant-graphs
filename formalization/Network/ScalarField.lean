module

public import Network.ScalarParameters

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! A global real analytic scalar field with the required displacement-dependent gain.
All fast vertices are used in the reference vector and in the equation. -/

open scoped ContDiff

namespace Example

variable {p m : ℕ} {d : Data p m} {κ σ : ℝ}

def scalarG (d : Data p m) (κ σ : ℝ) (x : Fin p → ℝ) (z : Fin m → ℝ) (i : Fin m) :=
  -d.loss.γ i * (z - ref d κ) i + (trans d σ x *ᵥ (z - ref d κ)) i +
    ∑ a, phi σ (x a) * d.gain (ref d κ) i a

def scalarField (d : Data p m) (κ σ : ℝ) (I : Set (Fin p)) : Field (uniform p m 1) :=
  fun x z => (slowField d σ I (0 : Fin 1) (ref d κ) x z,
    fun i => pack (scalarG d κ σ (phaseReal x) (fastVal 0 z) i))

theorem trans_mul (d : Data p m) (σ : ℝ) (x : Fin p → ℝ) (z : Fin m → ℝ) (i : Fin m) :
    (trans d σ x *ᵥ z) i = (d.loss.B *ᵥ z) i +
      ∑ a, (phi σ (x a) - σ) * (d.C a *ᵥ z) i := by
  simp only [trans,mulVec,dotProduct,Matrix.of_apply, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin m)) (t := Finset.univ (α := Fin p))]

theorem scalarG_raw (d : Data p m) (κ σ : ℝ) (x : Fin p → ℝ) (z : Fin m → ℝ) (i) :
    scalarG d κ σ x z i = -(d.loss.D *ᵥ (z - ref d κ)) i +
      ∑ a, (phi σ (x a) * d.gain z i a - σ * (d.C a *ᵥ (z - ref d κ)) i) := by
  rw [scalarG,trans_mul,Loss.D_mulVec,← add_assoc]
  have he : -d.loss.γ i * (z-ref d κ) i + (d.loss.B *ᵥ (z - ref d κ)) i =
      -(d.loss.γ i * (z-ref d κ) i - (d.loss.B *ᵥ (z - ref d κ)) i) := by ring
  rw [he, add_assoc, ← Finset.sum_add_distrib]
  apply congrArg
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Data.gain, Data.gain, mulVec_sub, Pi.sub_apply]
  ring

theorem scalarField_slow (d : Data p m) (κ σ : ℝ) (I : Set (Fin p)) :
    SlowRows d σ I (0 : Fin 1) (ref d κ) (scalarField d κ σ I) := fun _ _ => rfl

theorem scalarField_fast (d : Data p m) (κ σ : ℝ) (I : Set (Fin p)) (u : State (uniform p m 1)) (i) :
    (lifted (scalarField d κ σ I) u).2 i 0 =
      scalarG d κ σ (slowVal u.1) (fastVal 0 u.2) i := by
  change scalarG d κ σ (phaseReal (wrap u.1)) _ i = _
  simp only [scalarG, trans, phi_phaseReal]

theorem scalarG_analytic (d : Data p m) (κ : ℝ) (hs : 0 < σ) (i) :
    ContDiff ℝ ω (fun u : State (uniform p m 1) => scalarG d κ σ (slowVal u.1) (fastVal 0 u.2) i) := by
  have hx : ContDiff ℝ ω (fun u : State (uniform p m 1) => slowVal u.1) :=
    cont_slowVal.comp contDiff_fst
  have hy : ContDiff ℝ ω (fun u : State (uniform p m 1) => fastVal 0 u.2 - ref d κ) :=
    (cont_fastVal 0).comp contDiff_snd |>.sub contDiff_const
  have hv (a : Fin p) : ContDiff ℝ ω (fun u : State (uniform p m 1) => phi σ (slowVal u.1 a)) :=
    (phi_Cω hs).comp (contDiff_pi.mp hx a)
  have ht (j : Fin m) : ContDiff ℝ ω
      (fun u : State (uniform p m 1) => trans d σ (slowVal u.1) i j) :=
    contDiff_const.add (ContDiff.sum
      (f := fun a (u : State (uniform p m 1)) => (phi σ (slowVal u.1 a) - σ) * d.C a i j)
      fun a _ => ((hv a).sub contDiff_const).mul contDiff_const)
  simp only [scalarG, mulVec, dotProduct]
  exact ((contDiff_const.mul (contDiff_pi.mp hy i)).add
    (ContDiff.sum (f := fun j (u : State (uniform p m 1)) =>
        trans d σ (slowVal u.1) i j * (fastVal 0 u.2 - ref d κ) j)
      fun j _ => (ht j).mul (contDiff_pi.mp hy j))).add
    (ContDiff.sum (f := fun a (u : State (uniform p m 1)) =>
        phi σ (slowVal u.1 a) * d.gain (ref d κ) i a)
      fun a _ => (hv a).mul contDiff_const)

theorem scalarField_analytic (d : Data p m) (κ : ℝ) (hs : 0 < σ) (I : Set (Fin p)) :
    ContDiff ℝ ω (lifted (scalarField d κ σ I)) := by
  suffices h : ContDiff ℝ ω (fun u => (lifted (scalarField d κ σ I) u).2) from
    (slowField_analytic d hs I (0 : Fin 1) (ref d κ)).prodMk h
  refine contDiff_pi.mpr fun i => (contDiff_piLp 2).mpr fun k => ?_
  have he : k = 0 := Subsingleton.elim _ _
  subst k
  simp only [scalarField_fast]
  exact scalarG_analytic d κ hs i

theorem scalarG_forcing [NeZero m] (hd : d.Valid) (hs : ScalarSize d κ σ)
    (x : Fin p → ℝ) (i) : |scalarG d κ σ x 0 i| ≤ d.ε * d.f i := by
  have hmu : (d.loss.D *ᵥ ref d κ) i = (1-κ) * (d.ε*d.f i) := by
    rw [ref, Data.radii, mulVec_smul,mulVec_smul, hd.Dh]
    rfl
  rw [scalarG_raw,zero_sub,mulVec_neg,Pi.neg_apply,neg_neg,hmu]
  have hmain : 0 ≤ (1-κ) * (d.ε*d.f i) :=
    mul_nonneg (sub_nonneg.mpr hs.klt.le) (mul_pos hd.2.1 (hd.2.2.1 i)).le
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg hmain]
  suffices h : |∑ a, (phi σ (x a) * d.gain 0 i a - σ * (d.C a *ᵥ -ref d κ) i)| ≤ σ * cost d κ i by
    linarith only [h,hs.force i]
  rw [cost, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have hu := mul_nonneg hd.2.1.le (hd.2.2.2.2.2.2.1 i a)
  have hC : 0 ≤ (d.C a *ᵥ ref d κ) i :=
    mulVec_nonneg (hd.2.2.2.2.2.2.2.1 a) (ref_nonneg hd hs) i
  rw [Data.gain,mulVec_zero,Pi.zero_apply,add_zero,mulVec_neg,Pi.neg_apply,
    mul_neg,sub_neg_eq_add,mul_add]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hu,abs_of_nonneg (mul_nonneg hs.small.1.le hC)]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (phi_abs hs.small.1 _) hu) _

theorem scalarField_forcing [NeZero m] (hd : d.Valid) (hs : ScalarSize d κ σ)
    (I : Set (Fin p)) : d.Forcing (scalarField d κ σ I) := by
  intro x i
  change ‖pack (scalarG d κ σ (phaseReal x) (fastVal 0 (0 : Fast (uniform p m 1))) i)‖ ≤ _
  rw [norm_one, pack_get]
  exact scalarG_forcing hd hs _ _

end Example

end DirectedFastSlow

end
