module

public import Network.Rotation

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! The analytic field of §4.3 with all slow rows active.
The loss, forcing and coupling data are unchanged. -/

open scoped ContDiff

namespace Example

variable {p m : ℕ} {d : Data p m} {σ : ℝ}

def phaseSum (σ : ℝ) (c x : Fin p → ℝ) : ℝ := ∑ a, c a * phi σ (x a)
def phaseDiff (σ : ℝ) (c x v : Fin p → ℝ) : ℝ :=
  ∑ a, c a * (phi' σ (x a) * v a)

def edge (d : Data p m) (i j : Fin m) (a : Fin p) := d.C a i j

def planeG (d : Data p m) (σ : ℝ) (x : Fin p → ℝ) (z : Fast (uniform p m 2)) (i : Fin m) :=
  (-d.loss.γ i) • z i +
    (∑ j, spin (d.loss.B i j) (phaseSum σ (edge d i j) x) (z j)) +
    d.ε • spin (d.f i) (phaseSum σ (d.u i) x) axis

def planeField (d : Data p m) (σ : ℝ) : Field (uniform p m 2) :=
  fun x z => (slowField d σ univ (1 : Fin 2) 0 x z, planeG d σ (phaseReal x) z)

theorem plane_slow (d : Data p m) (σ : ℝ) :
    SlowRows d σ univ (1 : Fin 2) 0 (planeField d σ) := fun _ _ => rfl

theorem plane_fast (d : Data p m) (σ : ℝ) (y : State (uniform p m 2)) (i) :
    (lifted (planeField d σ) y).2 i = planeG d σ (slowVal y.1) y.2 i := by
  change planeG d σ (phaseReal (wrap y.1)) y.2 i = _
  simp only [planeG,phaseSum,phi_phaseReal]

theorem phaseSum_analytic (hs : 0 < σ) (c : Fin p → ℝ) :
    ContDiff ℝ ω (fun y : State (uniform p m 2) => phaseSum σ c (slowVal y.1)) := by
  have hx : ContDiff ℝ ω (fun y : State (uniform p m 2) => slowVal y.1) :=
    cont_slowVal.comp contDiff_fst
  unfold phaseSum
  exact ContDiff.sum (f := fun a (y : State (uniform p m 2)) => c a * phi σ (slowVal y.1 a))
    fun a _ => contDiff_const.mul ((phi_Cω hs).comp (contDiff_pi.mp hx a))

theorem plane_analytic (d : Data p m) (hs : 0 < σ) :
    ContDiff ℝ ω (lifted (planeField d σ)) := by
  suffices h : ContDiff ℝ ω (fun y => (lifted (planeField d σ) y).2) from
    (slowField_analytic d hs univ (1 : Fin 2) 0).prodMk h
  refine contDiff_pi.mpr fun i => ?_
  simp only [plane_fast,planeG]
  have hz (j) : ContDiff ℝ ω (fun y : State (uniform p m 2) => y.2 j) :=
    (contDiff_apply ℝ _ j).comp contDiff_snd
  exact (((contDiff_const (c := -d.loss.γ i)).smul (hz i)).add
    (ContDiff.sum (f := fun j (y : State (uniform p m 2)) =>
      spin (d.loss.B i j) (phaseSum σ (edge d i j) (slowVal y.1)) (y.2 j))
      fun j _ => spin_analytic _ (phaseSum_analytic hs _) (hz j))).add
    ((contDiff_const (c := d.ε)).smul
      (spin_analytic (d.f i) (phaseSum_analytic hs (d.u i)) (contDiff_const (c := axis))))

theorem plane_forcing (hd : d.Valid) (σ : ℝ) : d.Forcing (planeField d σ) := by
  intro x i
  change ‖planeG d σ (phaseReal x) 0 i‖ ≤ _
  simp [planeG,spin_zero, show ∀ t, spin (d.f i) t axis =
    d.f i • rot (t / d.f i) axis from fun t => ite_eq_right (hd.2.2.1 i).ne',
    norm_smul, abs_of_pos hd.2.1, abs_of_pos (hd.2.2.1 i)]

theorem phaseSum_deriv (hs : 0 < σ) (c : Fin p → ℝ)
    {x : ℝ → Fin p → ℝ} {t : ℝ} {v : Fin p → ℝ}
    (hx : ∀ a, HasDerivAt (fun s => x s a) (v a) t) :
    HasDerivAt (fun s => phaseSum σ c (x s)) (phaseDiff σ c (x t) v) t :=
  HasDerivAt.fun_sum (A := fun a s => c a * phi σ (x s a))
    (A' := fun a => c a * (phi' σ (x t a) * v a))
    fun a _ => ((phi_deriv hs _).comp t (hx a)).const_mul _

def spinDiff (b : ℝ) (σ : ℝ) (c x v : Fin p → ℝ) (z w : E 2) :=
  spin b (phaseSum σ c x) w + phaseDiff σ c x v • J (rot (phaseSum σ c x / b) z)

def planeDiff (d : Data p m) (σ : ℝ) (x : Fin p → ℝ) (z : Fast (uniform p m 2))
    (v : Fin p → ℝ) (w : Fast (uniform p m 2)) (i : Fin m) :=
  (-d.loss.γ i) • w i +
    (∑ j, spinDiff (d.loss.B i j) σ (edge d i j) x v (z j) (w j)) +
    d.ε • spinDiff (d.f i) σ (d.u i) x v axis 0

theorem plane_ray (d : Data p m) (hs : 0 < σ) (y v : State (uniform p m 2)) (i) :
    HasDerivAt (fun t : ℝ => (lifted (planeField d σ) (y + t • v)).2 i)
      (planeDiff d σ (slowVal y.1) y.2 (slowVal v.1) v.2 i) 0 := by
  let u := fun t : ℝ => y + t • v
  have hp (c : Fin p → ℝ) : HasDerivAt (fun t => phaseSum σ c (slowVal (u t).1))
      (phaseDiff σ c (slowVal y.1) (slowVal v.1)) 0 := by
    simpa only [u,zero_smul,add_zero] using phaseSum_deriv hs c (x := fun t => slowVal (u t).1)
      (v := slowVal v.1) (slow_deriv (ray_deriv y v))
  have hz (j) : HasDerivAt (fun t => (u t).2 j) (v.2 j) 0 := fast_row_deriv (ray_deriv y v) j
  have he : u 0 = y := by simp [u]
  have hsum (j) : HasDerivAt
      (fun t => spin (d.loss.B i j) (phaseSum σ (edge d i j) (slowVal (u t).1)) ((u t).2 j))
      (spinDiff (d.loss.B i j) σ (edge d i j) (slowVal y.1) (slowVal v.1) (y.2 j) (v.2 j)) 0 := by
    simpa only [he,spinDiff] using spin_deriv (d.loss.B i j) (hp (edge d i j)) (hz j)
  have hforce : HasDerivAt (fun t => spin (d.f i) (phaseSum σ (d.u i) (slowVal (u t).1)) axis)
      (spinDiff (d.f i) σ (d.u i) (slowVal y.1) (slowVal v.1) axis 0) 0 := by
    simpa only [he,spinDiff] using spin_deriv (d.f i) (hp (d.u i)) (hasDerivAt_const 0 axis)
  simp only [plane_fast,planeG,planeDiff]
  exact (((hz i).const_smul (-d.loss.γ i)).fun_add (HasDerivAt.fun_sum
    (A := fun j t => spin (d.loss.B i j) (phaseSum σ (edge d i j) (slowVal (u t).1)) ((u t).2 j))
    (A' := fun j => spinDiff (d.loss.B i j) σ (edge d i j) (slowVal y.1)
      (slowVal v.1) (y.2 j) (v.2 j)) fun j _ => hsum j)).fun_add (hforce.const_smul d.ε)

end Example

end DirectedFastSlow

end
