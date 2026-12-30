module

public import Network.Data
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Analytic profiles for the witnesses in §§3–4. The rational odd saturation
has the same sign and unit derivative at zero as the paper's hyperbolic tangent.
Its size and first derivative are bounded on the entire real line. -/

namespace Example

open scoped ContDiff

def sat (σ t : ℝ) := σ^2 * t / (σ^2 + t^2)
def sat' (σ t : ℝ) := σ^2 * (σ^2 - t^2) / (σ^2 + t^2)^2
def phi (σ t : ℝ) := sat σ (Real.sin t)
def phi' (σ t : ℝ) := sat' σ (Real.sin t) * Real.cos t
def H (t : ℝ) := Real.sin t * Real.cos t
def H' (t : ℝ) := 1 - 2 * Real.sin t ^ 2
def gate (t : ℝ) := 1 - Real.sin t ^ 4
def gate' (t : ℝ) := -(4 * Real.sin t ^ 3 * Real.cos t)
def topPhase := Real.pi / 2

variable {σ x : ℝ}

theorem topPhase_pos : 0 < topPhase := Real.pi_div_two_pos

@[simp] theorem sat_zero (σ : ℝ) : sat σ 0 = 0 := by simp [sat]
@[simp] theorem sat_neg (σ t : ℝ) : sat σ (-t) = -sat σ t := by simp [sat, neg_div]
@[simp] theorem sat'_zero (hs : 0 < σ) : sat' σ 0 = 1 := by
  unfold sat'
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,add_zero]
  rw [← sq, div_self (by positivity)]

@[simp] theorem phi_zero (σ : ℝ) : phi σ 0 = 0 := by simp [phi]
@[simp] theorem phi_neg (σ t : ℝ) : phi σ (-t) = -phi σ t := by simp [phi]
@[simp] theorem phi'_zero (hs : 0 < σ) : phi' σ 0 = 1 := by simp [phi',sat'_zero hs]
@[simp] theorem H_zero : H 0 = 0 := by simp [H]
@[simp] theorem H_neg (t : ℝ) : H (-t) = -H t := by simp [H]
@[simp] theorem H_top : H topPhase = 0 := by simp [H,topPhase]
@[simp] theorem H'_zero : H' 0 = 1 := by simp [H']
@[simp] theorem gate_zero : gate 0 = 1 := by simp [gate]
@[simp] theorem gate_neg (t : ℝ) : gate (-t) = gate t := by simp [gate]; ring
@[simp] theorem gate_top : gate topPhase = 0 := by simp [gate,topPhase]
@[simp] theorem gate'_zero : gate' 0 = 0 := by simp [gate']

theorem sat_Cω (hs : 0 < σ) : ContDiff ℝ ω (sat σ) := by
  unfold sat
  fun_prop (disch := intros; positivity)

theorem phi_Cω (hs : 0 < σ) : ContDiff ℝ ω (phi σ) :=
  (sat_Cω hs).comp Real.contDiff_sin

theorem H_Cω : ContDiff ℝ ω H := Real.contDiff_sin.mul Real.contDiff_cos

theorem gate_Cω : ContDiff ℝ ω gate := by unfold gate; fun_prop

theorem sat_deriv (hs : 0 < σ) (t : ℝ) : HasDerivAt (sat σ) (sat' σ t) t := by
  have h := ((hasDerivAt_id' t).const_mul (σ^2)).div
    (((hasDerivAt_id' t).pow 2).const_add (σ^2)) (by simp; positivity)
  convert h using 1
  · rfl
  · simp only [sat',Pi.pow_apply,Nat.cast_ofNat, Nat.reduceSub]
    ring

theorem phi_deriv (hs : 0 < σ) (t : ℝ) : HasDerivAt (phi σ) (phi' σ t) t :=
  (sat_deriv hs _).comp t (Real.hasDerivAt_sin t)

theorem H_deriv (t : ℝ) : HasDerivAt H (H' t) t := by
  convert (Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t) using 1
  · rfl
  · unfold H'
    linarith only [Real.sin_sq_add_cos_sq t]

theorem gate_deriv (t : ℝ) : HasDerivAt gate (gate' t) t := by
  convert (((Real.hasDerivAt_sin t).pow 4).const_sub 1) using 1
  · rfl
  · norm_num [gate']

theorem sat_abs (hs : 0 < σ) (t : ℝ) : |sat σ t| ≤ σ := by
  rw [sat, abs_div, abs_mul, abs_of_nonneg (sq_nonneg σ),
    abs_of_pos (by positivity : 0 < σ^2 + t^2), div_le_iff₀ (by positivity)]
  have h : σ * |t| ≤ σ^2 + t^2 := by
    nlinarith [sq_nonneg (σ - |t|),sq_abs t, sq_nonneg t]
  linarith only [mul_le_mul_of_nonneg_left h hs.le]

theorem sat'_abs (hs : 0 < σ) (t : ℝ) : |sat' σ t| ≤ 1 := by
  rw [sat',abs_div,abs_mul,abs_of_nonneg (sq_nonneg σ),
    abs_of_nonneg (sq_nonneg (σ^2+t^2)),div_le_iff₀ (by positivity),one_mul,sq (σ^2+t^2)]
  exact mul_le_mul (le_add_of_nonneg_right (sq_nonneg _))
    (abs_sub_le_iff.mpr ⟨by linarith [sq_nonneg t], by linarith [sq_nonneg σ]⟩)
    (abs_nonneg _) (by positivity)

theorem phi_abs (hs : 0 < σ) (t : ℝ) : |phi σ t| ≤ σ := sat_abs hs _
theorem phi'_abs (hs : 0 < σ) (t : ℝ) : |phi' σ t| ≤ 1 := by
  rw [phi',abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (sat'_abs hs _)

theorem gate_bounds (t : ℝ) : 0 ≤ gate t ∧ gate t ≤ 1 := by
  have ht := Real.abs_sin_le_one t
  unfold gate
  exact ⟨sub_nonneg.mpr (by exact (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ht)),
    sub_le_self _ (by positivity)⟩

theorem gate'_abs (t : ℝ) : |gate' t| ≤ 4 * Real.sin t ^ 2 := by
  rw [gate',abs_neg,abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<4),
    pow_succ, sq_abs, ← mul_assoc, mul_assoc _ |Real.sin t|]
  exact mul_le_of_le_one_right (by positivity)
    ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (Real.abs_sin_le_one _))

theorem diag_upper {L u : ℝ} (hu : |u| ≤ L/2) (t : ℝ) :
    L * H' t + gate' t * u ≤ L := by
  have h := (le_abs_self (gate' t * u)).trans
    ((abs_mul _ _).le.trans (mul_le_mul (gate'_abs _) hu (abs_nonneg _) (by positivity)))
  unfold H'
  linarith only [h]

theorem sat_pos (hs : 0 < σ) (hx : 0 < x) : 0 < sat σ x := by unfold sat; positivity
theorem sat_nonneg (hs : 0 < σ) (hx : 0 ≤ x) : 0 ≤ sat σ x := by unfold sat; positivity
theorem phi_pos (hs : 0 < σ) (hx : 0 < x) (hx' : x ≤ topPhase) : 0 < phi σ x :=
  sat_pos hs (Real.sin_pos_of_pos_of_lt_pi hx (hx'.trans_lt (by
    unfold topPhase; linarith [Real.pi_pos])))

theorem phi_nonneg (hs : 0 < σ) (hx : 0 ≤ x) (hx' : x ≤ topPhase) : 0 ≤ phi σ x := by
  rcases hx.eq_or_lt with rfl | h
  · simp
  · exact (phi_pos hs h hx').le

theorem H_nonneg (hx : 0 ≤ x) (hx' : x ≤ topPhase) : 0 ≤ H x :=
  mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx (hx'.trans (by
    unfold topPhase; linarith [Real.pi_pos])))
    (Real.cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr topPhase_pos.le).trans hx,hx'⟩)

theorem H_pos (hx : 0 < x) (hx' : x < topPhase) : 0 < H x :=
  mul_pos (Real.sin_pos_of_pos_of_lt_pi hx (hx'.trans (by
    unfold topPhase; linarith [Real.pi_pos])))
    (Real.cos_pos_of_mem_Ioo ⟨(neg_nonpos.mpr topPhase_pos.le).trans_lt hx,hx'⟩)

end Example

end DirectedFastSlow

end
