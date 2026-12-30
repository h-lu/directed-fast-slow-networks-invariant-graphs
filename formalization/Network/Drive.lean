module

public import Network.Uniform

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Slow equations shared by the scalar and planar analytic examples. -/

open scoped ContDiff

namespace Example

variable {p m q : ℕ} [NeZero q] {σ : ℝ} {d : Data p m}

def phaseReal (x : Phase (uniform p m q)) (a : Fin p) : ℝ :=
  Real.Angle.toReal (x a 0)

@[simp] theorem sin_phaseReal (x : Lift (uniform p m q)) (a : Fin p) :
    Real.sin (phaseReal (wrap x) a) = Real.sin (slowVal x a) := by
  exact (Real.Angle.sin_toReal (slowVal x a : Real.Angle)).trans (Real.Angle.sin_coe _)

@[simp] theorem cos_phaseReal (x : Lift (uniform p m q)) (a : Fin p) :
    Real.cos (phaseReal (wrap x) a) = Real.cos (slowVal x a) := by
  exact (Real.Angle.cos_toReal (slowVal x a : Real.Angle)).trans (Real.Angle.cos_coe _)

@[simp] theorem phi_phaseReal (x : Lift (uniform p m q)) (a : Fin p) :
    phi σ (phaseReal (wrap x) a) = phi σ (slowVal x a) := by simp [phi]

def offL (d : Data p m) (a c : Fin p) := if c = a then 0 else d.L a c

def input (d : Data p m) (σ : ℝ) (x : Fin p → ℝ) (Y : Fin m → ℝ) (a : Fin p) :=
  (∑ c, offL d a c * phi σ (x c)) + ∑ i, d.P a i * sat σ (Y i)

def drive (d : Data p m) (σ : ℝ) (I : Set (Fin p)) (x : Fin p → ℝ) (Y : Fin m → ℝ)
    (a : Fin p) := if a ∈ I then
    -(d.L a a * H (x a) + gate (x a) * input d σ x Y a) else 0

def slowField (d : Data p m) (σ : ℝ) (I : Set (Fin p)) (j : Fin q) (c : Fin m → ℝ)
    (x : Phase (uniform p m q)) (z : Fast (uniform p m q)) : Lift (uniform p m q) :=
  ofSlow m q (drive d σ I (phaseReal x) (fastVal j z - c))

theorem slowField_wrap (d : Data p m) (σ : ℝ) (I : Set (Fin p)) (j : Fin q) (c : Fin m → ℝ)
    (x : Lift (uniform p m q)) (z : Fast (uniform p m q)) :
    slowField d σ I j c (wrap x) z = ofSlow m q (drive d σ I (slowVal x) (fastVal j z - c)) := by
  apply congrArg (ofSlow m q)
  funext a
  simp only [drive, H, gate, input, sin_phaseReal, cos_phaseReal, phi_phaseReal]

def Small (d : Data p m) (σ : ℝ) : Prop :=
  0 < σ ∧ ∀ a, ((∑ c, offL d a c) + ∑ i, d.P a i) * σ ≤ d.L a a / 2

theorem eventually_small (hd : d.Valid) : ∀ᶠ σ in 𝓝[>] 0, Small d σ := by
  refine eventually_mem_nhdsWithin.and (eventually_all.mpr fun a => ?_)
  have hc : Continuous (fun σ => ((∑ c, offL d a c) + ∑ i, d.P a i) * σ) :=
    continuous_const.mul continuous_id
  exact hc.continuousWithinAt.tendsto.eventually (ge_mem_nhds (by
    simpa using half_pos (hd.2.2.2.2.1 a)))

theorem offL_nn (hd : d.Valid) (a c) : 0 ≤ offL d a c := by
  by_cases h : c = a
  · simp [offL,h]
  · simpa [offL,h] using hd.2.2.2.1 a c

theorem input_abs (hd : d.Valid) (hs : Small d σ) (x : Fin p → ℝ) (Y : Fin m → ℝ) (a) :
    |input d σ x Y a| ≤ d.L a a / 2 := by
  refine (abs_add_le _ _).trans (le_trans ?_ (hs.2 a))
  rw [add_mul, Finset.sum_mul, Finset.sum_mul]
  apply add_le_add
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [abs_mul,abs_of_nonneg (offL_nn hd a c)]
    exact mul_le_mul_of_nonneg_left (phi_abs hs.1 _) (offL_nn hd a c)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hP := hd.2.2.2.2.2.1 a i
    rw [abs_mul,abs_of_nonneg hP]
    exact mul_le_mul_of_nonneg_left (sat_abs hs.1 _) hP

theorem drive_analytic {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (d : Data p m) (hs : 0 < σ) (I : Set (Fin p)) {x : V → Fin p → ℝ} {Y : V → Fin m → ℝ}
    (hx : ContDiff ℝ ω x) (hY : ContDiff ℝ ω Y) :
    ContDiff ℝ ω (fun t => drive d σ I (x t) (Y t)) := by
  refine contDiff_pi.mpr fun a => ?_
  have hx' := contDiff_pi.mp hx
  have hY' := contDiff_pi.mp hY
  by_cases ha : a ∈ I
  · simp only [drive,ite_eq_left ha,input]
    refine ContDiff.neg (ContDiff.add (ContDiff.mul contDiff_const (H_Cω.comp (hx' a)))
      (ContDiff.mul (gate_Cω.comp (hx' a)) (ContDiff.add ?_ ?_)))
    · exact ContDiff.sum (f := fun c t => offL d a c * phi σ (x t c))
        fun c _ => contDiff_const.mul ((phi_Cω hs).comp (hx' c))
    · exact ContDiff.sum (f := fun i t => d.P a i * sat σ (Y t i))
        fun i _ => contDiff_const.mul ((sat_Cω hs).comp (hY' i))
  · simp only [drive,ite_eq_right ha]
    exact contDiff_const

theorem slowField_analytic (d : Data p m) (hs : 0 < σ) (I : Set (Fin p))
    (j : Fin q) (c : Fin m → ℝ) : ContDiff ℝ ω
      (fun u : State (uniform p m q) => slowField d σ I j c (wrap u.1) u.2) := by
  simp only [slowField_wrap]
  exact (cont_ofSlow m q).comp (drive_analytic d hs I
    (cont_slowVal.comp contDiff_fst) ((cont_fastVal j).comp contDiff_snd |>.sub contDiff_const))

def inputDiff (d : Data p m) (σ : ℝ) (x : Fin p → ℝ) (Y : Fin m → ℝ)
    (v : Fin p → ℝ) (w : Fin m → ℝ) (a : Fin p) :=
  (∑ c, offL d a c * (phi' σ (x c) * v c)) + ∑ i, d.P a i * (sat' σ (Y i) * w i)

def driveDiff (d : Data p m) (σ : ℝ) (I : Set (Fin p)) (x : Fin p → ℝ) (Y : Fin m → ℝ)
    (v : Fin p → ℝ) (w : Fin m → ℝ) (a : Fin p) := if a ∈ I then
    -((d.L a a * H' (x a) + gate' (x a) * input d σ x Y a) * v a +
      gate (x a) * inputDiff d σ x Y v w a) else 0

theorem drive_deriv (d : Data p m) (hs : 0 < σ) (I : Set (Fin p))
    {x : ℝ → Fin p → ℝ} {Y : ℝ → Fin m → ℝ} {t : ℝ} {v : Fin p → ℝ} {w : Fin m → ℝ}
    (hx : ∀ a, HasDerivAt (fun s => x s a) (v a) t)
    (hY : ∀ i, HasDerivAt (fun s => Y s i) (w i) t) (a) :
    HasDerivAt (fun s => drive d σ I (x s) (Y s) a)
      (driveDiff d σ I (x t) (Y t) v w a) t := by
  by_cases ha : a ∈ I
  · have hi : HasDerivAt (fun s => input d σ (x s) (Y s) a)
        (inputDiff d σ (x t) (Y t) v w a) t := by
      unfold input inputDiff
      exact (HasDerivAt.fun_sum (A := fun c s => offL d a c * phi σ (x s c))
        (A' := fun c => offL d a c * (phi' σ (x t c) * v c))
        (fun c _ => ((phi_deriv hs _).comp t (hx c)).const_mul _)).fun_add
        (HasDerivAt.fun_sum (A := fun i s => d.P a i * sat σ (Y s i))
          (A' := fun i => d.P a i * (sat' σ (Y t i) * w i))
          (fun i _ => ((sat_deriv hs _).comp t (hY i)).const_mul _))
    have h := (((H_deriv _).comp t (hx a) |>.const_mul (d.L a a)).fun_add
      (((gate_deriv _).comp t (hx a)).fun_mul hi)).neg
    simp only [drive,driveDiff,ite_eq_left ha]
    convert h using 1
    · rfl
    · simp only [Function.comp_apply]
      ring
  · simp only [drive,driveDiff,ite_eq_right ha]
    exact hasDerivAt_const _ _

end Example

end DirectedFastSlow

end
