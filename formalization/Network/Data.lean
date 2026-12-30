module

public import Network.Spectral
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! The prescribed radii and the passage from Definition 1.1 to the fast-time bounds. -/

variable {p m : ℕ} {l : Loss m} {b : Bounds p m} {d : Data p m}
variable {n : Dims p m} {f : Field n}

theorem Loss.D_mulVec (l : Loss m) (x : Fin m → ℝ) (i : Fin m) :
    (l.D *ᵥ x) i = l.γ i * x i - (l.B *ᵥ x) i := by
  rw [Loss.D, sub_mulVec, Pi.sub_apply, mulVec_diagonal]

theorem Loss.Contracting.metzler (h : l.Contracting) : Metzler (-l.D) := by
  intro i j hij
  simpa [D, diagonal_apply_ne _ hij] using h.2.1 i j

theorem Loss.Contracting.stable (h : l.Contracting) : sa (-l.D) < 0 := neg_pos.mp h.2.2.2

theorem Bounds.Valid.nonneg (h : b.Valid) : Nonneg b.influence := by
  rintro (a|i) (c|j)
  · exact h.2.1 a c
  · exact h.2.2.2.1 a j
  · exact h.2.2.2.2 i c
  · exact h.1.2.1 i j

section Positive
variable [NeZero m]

theorem Loss.Contracting.unit (h : l.Contracting) : IsUnit l.D.det :=
  (isUnit_iff_isUnit_det _).mp <| (IsUnit.neg_iff _).mp (h.metzler.unit_of_stable h.stable)

theorem Data.Valid.Dh (h : d.Valid) : d.loss.D *ᵥ d.h = d.f := by
  rw [Data.h, mulVec_mulVec, mul_nonsing_inv _ h.1.unit, one_mulVec]

theorem Data.Valid.h_pos (h : d.Valid) (i : Fin m) : 0 < d.h i := by
  apply h.1.metzler.positive_of_mulVec_neg h.1.stable _ i
  rw [neg_mulVec, h.Dh]
  exact fun j => neg_neg_of_pos (h.2.2.1 j)

theorem Data.Valid.radii_pos (h : d.Valid) (i : Fin m) : 0 < d.radii i :=
  mul_pos h.2.1 (h.h_pos i)

theorem Data.Valid.balance (h : d.Valid) (i : Fin m) :
    d.loss.γ i * d.radii i - (d.loss.B *ᵥ d.radii) i = d.ε * d.f i := by
  rw [← Loss.D_mulVec, Data.radii, mulVec_smul, h.Dh]
  rfl

theorem Data.Valid.bounds_valid (h : d.Valid) : d.bounds.Valid := by
  have hh := h.h_pos
  obtain ⟨hl, he, _, hL, hdiag, hP, hu, hC, _⟩ := h
  refine ⟨hl, fun a c => mul_nonneg he.le (hL a c), fun a => mul_pos he (hdiag a),
    fun a i => mul_nonneg he.le (hP a i), fun i a => ?_⟩
  exact mul_nonneg he.le (add_nonneg (hu i a)
    (mulVec_nonneg (hC a) (fun j => (hh j).le) i))

end Positive

theorem Data.Valid.gain_le (h : d.Valid) {z : Fast n} (hz : z ∈ d.product n) (i a) :
    d.gain (lengths z) i a ≤ d.bounds.V i a := by
  have hz' : lengths z ≤ d.radii := by simpa [Data.product, balls] using hz
  have hC := h.2.2.2.2.2.2.2.1 a
  have hle := mulVec_mono hC hz' i
  rw [Data.radii, mulVec_smul, Pi.smul_apply, smul_eq_mul] at hle
  change d.ε * d.u i a + _ ≤ d.ε * (d.u i a + _)
  rw [mul_add]
  exact add_le_add_right hle _

theorem balls_eq (center : Fast n) (r : Fin m → ℝ) :
    balls center r = {z | ∀ i, z i ∈ Metric.closedBall (center i) (r i)} := by
  ext z
  simp only [balls, mem_ofPred_eq, Pi.le_def, lengths, Pi.sub_apply, Metric.mem_closedBall,
    dist_eq_norm]

theorem compact_balls (center : Fast n) (r : Fin m → ℝ) : IsCompact (balls center r) := by
  rw [balls_eq]
  exact isCompact_pi_infinite fun i => isCompact_closedBall (center i) (r i)

theorem convex_balls (center : Fast n) (r : Fin m → ℝ) : Convex ℝ (balls center r) := by
  rw [balls_eq]
  exact fun _ hx _ hy _ _ ha hb hab i =>
    convex_closedBall (center i) (r i) (hx i) (hy i) ha hb hab

theorem convex_tube {Z : Set (Fast n)} (h : Convex ℝ Z) : Convex ℝ (tube Z) :=
  fun _ hx _ hy _ _ ha hb hab => h hx hy ha hb hab

theorem closed_tube {Z : Set (Fast n)} (h : IsClosed Z) : IsClosed (tube Z) :=
  h.preimage continuous_snd

/-- Apply the fast-time multiplier to the slow rows only. -/
def rescale (ε : ℝ) (f : Field n) : Field n := fun x z => (ε • (f x z).1, (f x z).2)

@[simp] theorem lift_rescale (ε : ℝ) (f : Field n) : lifted (rescale ε f) = velocity ε f := rfl

@[simp] theorem velocity_rescale (ε : ℝ) (f : Field n) :
    velocity 1 (rescale ε f) = velocity ε f := by
  funext y
  simp only [velocity, one_smul]
  rfl

@[simp] theorem solves_rescale (ε : ℝ) (f : Field n) :
    Solves 1 (rescale ε f) = Solves ε f := by
  funext I y
  simp only [Solves, velocity_rescale]

@[simp] theorem forward_rescale (ε : ℝ) (f : Field n) :
    Forward 1 (rescale ε f) = Forward ε f := by
  funext Z
  simp only [Forward, solves_rescale]

@[simp] theorem inProduct_rescale (ε : ℝ) (f : Field n) :
    InProduct 1 (rescale ε f) = InProduct ε f := by
  funext Z ψ
  simp only [InProduct, Invariant, solves_rescale]

@[simp] theorem past_rescale (ε : ℝ) (f : Field n) :
    HasPast 1 (rescale ε f) = HasPast ε f := by
  funext Z u
  simp only [HasPast, solves_rescale]

theorem C1Near.rescale {Z : Set (Fast n)} (hf : C1Near Z f) (ε : ℝ) :
    C1Near Z (DirectedFastSlow.rescale ε f) := by
  obtain ⟨O, ho, hz, hc⟩ := hf
  exact ⟨O, ho, hz, (hc.fst.const_smul ε).prodMk hc.snd⟩

theorem Fx_rescale (ε : ℝ) (f : Field n) (y : State n) (a c) :
    Fx (rescale ε f) y a c = ε • Fx f y a c := by
  exact congrFun (fderiv_const_smul_field (𝕜 := ℝ)
    (f := fun v => (lifted f (Function.update y.1 c v, y.2)).1 a) ε) (y.1 c)

theorem Fz_rescale (ε : ℝ) (f : Field n) (y : State n) (a i) :
    Fz (rescale ε f) y a i = ε • Fz f y a i := by
  exact congrFun (fderiv_const_smul_field (𝕜 := ℝ)
    (f := fun v => (lifted f (y.1, Function.update y.2 i v)).1 a) ε) (y.2 i)

theorem Data.Admissible.fast_bounds (hf : d.Admissible f) (hd : d.Valid)
    (y : State n) (hy : y ∈ tube (d.product n)) :
    DerivativeBounds d.loss d.bounds.A d.bounds.U (fun i a => d.bounds.V i a)
      (rescale d.ε f) y := by
  obtain ⟨hG, hB, hg, hF, hL, hP⟩ := hf.2.2 y hy
  refine ⟨hG, hB, fun i a => (hg i a).trans (hd.gain_le (z := y.2) hy i a),
    fun a v => ?_, fun a c hca => ?_, fun a i => ?_⟩
  · rw [Fx_rescale, smul_apply, real_inner_smul_right]
    change -(d.ε * d.L a a) * _ ≤ _
    simpa only [mul_neg, ← mul_assoc, neg_mul] using
      mul_le_mul_of_nonneg_left (hF a v) hd.2.1.le
  · rw [Fx_rescale, norm_smul, Real.norm_of_nonneg hd.2.1.le]
    exact mul_le_mul_of_nonneg_left (hL a c hca) hd.2.1.le
  · rw [Fz_rescale, norm_smul, Real.norm_of_nonneg hd.2.1.le]
    exact mul_le_mul_of_nonneg_left (hP a i) hd.2.1.le

theorem Data.Admissible.onProduct (hf : d.Admissible f) (hd : d.Valid)
    (hfwd : Forward d.ε f (d.product n)) :
    d.bounds.OnProduct (d.product n) (rescale d.ε f) :=
  ⟨hf.1.rescale _, by simpa only [forward_rescale], hf.fast_bounds hd⟩

end DirectedFastSlow

end
