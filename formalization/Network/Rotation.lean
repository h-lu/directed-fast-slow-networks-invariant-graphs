module

public import Network.DriveBounds
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Plane rotations in the two-dimensional Euclidean fast blocks of §4.3. -/

open scoped ContDiff

namespace Example

theorem plane_deriv {x : ℝ → E 2} {v : E 2} {t : ℝ}
    (h₀ : HasDerivAt (fun s => x s 0) (v 0) t)
    (h₁ : HasDerivAt (fun s => x s 1) (v 1) t) : HasDerivAt x v t := by
  have h : HasDerivAt (fun s i => x s i) (fun i => v i) t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt t h

@[simp] theorem sum_get {ι : Type} (s : Finset ι) (z : ι → E 2) (j) :
    (∑ i ∈ s, z i) j = ∑ i ∈ s, z i j :=
  map_sum (EuclideanSpace.proj (𝕜 := ℝ) j) z s

def J (z : E 2) : E 2 := !₂[-z 1,z 0]
def rot (θ : ℝ) (z : E 2) : E 2 :=
  !₂[Real.cos θ * z 0 - Real.sin θ * z 1, Real.sin θ * z 0 + Real.cos θ * z 1]
def axis : E 2 := !₂[1,0]

@[simp] theorem J_fst (z : E 2) : J z 0 = -z 1 := rfl
@[simp] theorem J_snd (z : E 2) : J z 1 = z 0 := rfl
@[simp] theorem rot_fst (θ : ℝ) (z : E 2) :
    rot θ z 0 = Real.cos θ * z 0 - Real.sin θ * z 1 := rfl
@[simp] theorem rot_snd (θ : ℝ) (z : E 2) :
    rot θ z 1 = Real.sin θ * z 0 + Real.cos θ * z 1 := rfl
@[simp] theorem axis_fst : axis 0 = 1 := rfl
@[simp] theorem axis_snd : axis 1 = 0 := rfl

@[simp] theorem J_zero : J 0 = 0 := by ext i; fin_cases i <;> simp
@[simp] theorem rot_zero (θ : ℝ) : rot θ 0 = 0 := by ext i; fin_cases i <;> simp
@[simp] theorem rot_id (z : E 2) : rot 0 z = z := by ext i; fin_cases i <;> simp
@[simp] theorem J_inner (z : E 2) : ⟪z,J z⟫_ℝ = 0 := by
  simp [PiLp.inner_apply,Fin.sum_univ_two,mul_comm]

theorem plane_sq (z : E 2) : ‖z‖^2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [Fin.sum_univ_two,sq]

@[simp] theorem norm_J (z : E 2) : ‖J z‖ = ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp [plane_sq,add_comm]

@[simp] theorem norm_rot (θ : ℝ) (z : E 2) : ‖rot θ z‖ = ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [plane_sq,rot_fst,rot_snd]
  linarith only [congrArg (· * (z 0 ^ 2 + z 1 ^ 2)) (Real.sin_sq_add_cos_sq θ)]

@[simp] theorem norm_axis : ‖axis‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  simp [plane_sq]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem J_analytic {z : V → E 2} (hz : ContDiff ℝ ω z) :
    ContDiff ℝ ω (fun s => J (z s)) := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact ((contDiff_piLp 2).mp hz 1).neg
  · exact (contDiff_piLp 2).mp hz 0

theorem rot_analytic {θ : V → ℝ} {z : V → E 2}
    (hθ : ContDiff ℝ ω θ) (hz : ContDiff ℝ ω z) :
    ContDiff ℝ ω (fun s => rot (θ s) (z s)) := by
  have h0 := (contDiff_piLp 2).mp hz 0
  have h1 := (contDiff_piLp 2).mp hz 1
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact (hθ.cos.mul h0).sub (hθ.sin.mul h1)
  · exact (hθ.sin.mul h0).add (hθ.cos.mul h1)

theorem J_deriv {z : ℝ → E 2} {w : E 2} {t : ℝ} (hz : HasDerivAt z w t) :
    HasDerivAt (fun s => J (z s)) (J w) t :=
  plane_deriv (get_deriv hz 1).neg (get_deriv hz 0)

theorem rot_deriv {θ : ℝ → ℝ} {z : ℝ → E 2} {w : E 2} {u t : ℝ}
    (hθ : HasDerivAt θ u t) (hz : HasDerivAt z w t) :
    HasDerivAt (fun s => rot (θ s) (z s)) (rot (θ t) w + u • J (rot (θ t) (z t))) t := by
  apply plane_deriv
  · convert (hθ.cos.fun_mul (get_deriv hz 0)).fun_sub (hθ.sin.fun_mul (get_deriv hz 1)) using 1
    · rfl
    · simp; ring
  · convert (hθ.sin.fun_mul (get_deriv hz 0)).fun_add (hθ.cos.fun_mul (get_deriv hz 1)) using 1
    · rfl
    · simp; ring

/-- The zero-transmission case includes the skew diagonal. For absent
off-diagonal edges the angle numerator vanishes by the support hypothesis. -/
def spin (b θ : ℝ) (z : E 2) : E 2 :=
  if b = 0 then θ • J z else b • rot (θ / b) z

@[simp] theorem spin_zero (b θ : ℝ) : spin b θ 0 = 0 := by simp [spin]
@[simp] theorem spin_id (b : ℝ) (z : E 2) : spin b 0 z = b • z := by
  by_cases hb : b = 0 <;> simp [spin,hb]

theorem spin_analytic (b : ℝ) {θ : V → ℝ} {z : V → E 2}
    (hθ : ContDiff ℝ ω θ) (hz : ContDiff ℝ ω z) :
    ContDiff ℝ ω (fun s => spin b (θ s) (z s)) := by
  by_cases hb : b = 0
  · simp only [spin,ite_eq_left hb]
    exact hθ.smul (J_analytic hz)
  · simp only [spin,ite_eq_right hb]
    exact (contDiff_const (c := b)).smul (rot_analytic (hθ.div_const b) hz)

theorem spin_deriv (b : ℝ) {θ : ℝ → ℝ} {z : ℝ → E 2} {w : E 2} {u t : ℝ}
    (hθ : HasDerivAt θ u t) (hz : HasDerivAt z w t) :
    HasDerivAt (fun s => spin b (θ s) (z s))
      (spin b (θ t) w + u • J (rot (θ t / b) (z t))) t := by
  by_cases hb : b = 0
  · simp only [spin,hb,ite_true,div_zero,rot_id]
    exact hθ.smul (J_deriv hz)
  · simp only [spin,ite_eq_right hb]
    have h := (rot_deriv (hθ.div_const b) hz).const_smul b
    rw [smul_add,smul_smul,mul_div_cancel₀ _ hb] at h
    exact h

end Example

end DirectedFastSlow

end
