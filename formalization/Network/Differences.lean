module

public import Network.Blocks
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! One-sided block comparisons. Distances here are on the cover.
For histories one can translate a lift before applying the comparison. -/

variable {p m : ℕ} {n : Dims p m} {f : Field n} {Z : Set (Fast n)} {b : Bounds p m}

/-- Block lengths of a slow lift, including a difference of lifts. -/
def slowSize (x : Lift n) : Fin p → ℝ := fun a => ‖x a‖

theorem clm_inner_bound {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {T : X →L[ℝ] Y} {r : ℝ} (h : ‖T‖ ≤ r) (u : Y) (v : X) :
    |⟪u, T v⟫_ℝ| ≤ ‖u‖ * (r * ‖v‖) :=
  (abs_real_inner_le_norm _ _).trans <| mul_le_mul_of_nonneg_left
    ((T.le_opNorm v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)

theorem slow_variation {y : State n} (h : DifferentiableAt ℝ (lifted f) y)
    (hb : DerivativeBounds b.loss b.A b.U (fun i a => b.V i a) f y)
    (v : State n) (a) :
    -⟪v.1 a, fderiv ℝ (fun u => (lifted f u).1 a) y v⟫_ℝ ≤
      ‖v.1 a‖ * ((b.A *ᵥ slowSize v.1) a + (b.U *ᵥ lengths v.2) a) := by
  obtain ⟨_, _, _, hF, hA, hU⟩ := hb
  rw [block_F h, inner_add_right, inner_sum, inner_sum, neg_add, mul_add]
  apply add_le_add
  · rw [← Finset.sum_neg_distrib, mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    by_cases he : c = a
    · subst c
      change -_ ≤ ‖v.1 a‖ * (b.A a a * ‖v.1 a‖)
      linarith only [hF a (v.1 a)]
    · exact (neg_le_abs _).trans (clm_inner_bound (hA a c he) _ _)
  · rw [← Finset.sum_neg_distrib, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (neg_le_abs _).trans (clm_inner_bound (hU a i) _ _)

theorem fast_variation {y : State n} (h : DifferentiableAt ℝ (lifted f) y)
    (hl : b.loss.Contracting)
    (hb : DerivativeBounds b.loss b.A b.U (fun i a => b.V i a) f y)
    (v : State n) (i) :
    ⟪v.2 i, fderiv ℝ (fun u => (lifted f u).2 i) y v⟫_ℝ ≤
      ‖v.2 i‖ * ((b.V *ᵥ slowSize v.1) i + ((-b.loss.D) *ᵥ lengths v.2) i) := by
  obtain ⟨hG, hB, hV, _⟩ := hb
  rw [block_G h, inner_add_right, inner_sum, inner_sum, mul_add]
  apply add_le_add
  · rw [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => (le_abs_self _).trans (clm_inner_bound (hV i a) _ _)
  · rw [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases he : j = i
    · subst j
      simp only [Loss.D, Matrix.neg_apply, Matrix.sub_apply, diagonal_apply_eq, hl.2.2.1 i, sub_zero, lengths]
      linarith only [hG i (v.2 i)]
    · simp only [Loss.D, Matrix.neg_apply, Matrix.sub_apply, diagonal_apply_ne _ (Ne.symm he), zero_sub,
        neg_neg]
      exact (le_abs_self _).trans (clm_inner_bound (hB i j he) _ _)

theorem slow_difference (hZ : Convex ℝ Z) (hc : C1Near Z f)
    (hb : ∀ y ∈ tube Z, DerivativeBounds b.loss b.A b.U (fun i a => b.V i a) f y)
    {x y : State n} (hx : x ∈ tube Z) (hy : y ∈ tube Z) (a) :
    -⟪(x - y).1 a, (lifted f x).1 a - (lifted f y).1 a⟫_ℝ ≤
      ‖(x - y).1 a‖ * ((b.A *ᵥ slowSize (x - y).1) a + (b.U *ᵥ lengths (x - y).2) a) := by
  obtain ⟨u, hu, he⟩ := inner_mvt (convex_tube hZ) hx hy (fun z => (lifted f z).1 a)
    (fun _ hz => hc.diffF hz a) ((x - y).1 a)
  rw [he]
  exact slow_variation (hc.diff hu) (hb u hu) (x - y) a

theorem fast_difference (hZ : Convex ℝ Z) (hc : C1Near Z f)
    (hl : b.loss.Contracting)
    (hb : ∀ y ∈ tube Z, DerivativeBounds b.loss b.A b.U (fun i a => b.V i a) f y)
    {x y : State n} (hx : x ∈ tube Z) (hy : y ∈ tube Z) (i) :
    ⟪(x - y).2 i, (lifted f x).2 i - (lifted f y).2 i⟫_ℝ ≤
      ‖(x - y).2 i‖ *
        ((b.V *ᵥ slowSize (x - y).1) i + ((-b.loss.D) *ᵥ lengths (x - y).2) i) := by
  obtain ⟨u, hu, he⟩ := inner_mvt (convex_tube hZ) hx hy (fun z => (lifted f z).2 i)
    (fun _ hz => hc.diffG hz i) ((x - y).2 i)
  rw [he]
  exact fast_variation (hc.diff hu) hl (hb u hu) (x - y) i

theorem Data.Admissible.radial {d : Data p m} [NeZero m]
    (hf : d.Admissible f) (hd : d.Valid) (x : Lift n) {z : Fast n}
    (hz : z ∈ d.product n) (i : Fin m) :
    ⟪z i, (f (wrap x) z).2 i⟫_ℝ ≤
      ‖z i‖ * (d.ε * d.f i - (d.loss.D *ᵥ lengths z) i) := by
  have h0 : (0 : Fast n) ∈ d.product n := by
    intro j
    simpa [lengths] using (hd.radii_pos j).le
  have h := fast_difference (b := d.bounds) (Z := d.product n) (convex_balls _ _)
    (hf.1.rescale d.ε) hd.1 (hf.fast_bounds hd) (x := (x,z)) (y := (x,0)) hz h0 i
  have hs : slowSize (0 : Lift n) = 0 := by ext a; simp [slowSize]
  simp only [Prod.snd_sub, Prod.fst_sub, sub_zero, sub_self, hs, mulVec_zero, Pi.zero_apply,
    zero_add, neg_mulVec, Pi.neg_apply, lifted, rescale, Data.bounds, inner_sub_right] at h
  have h' := (real_inner_le_norm (z i) ((f (wrap x) 0).2 i)).trans
    (mul_le_mul_of_nonneg_left (hf.2.1 (wrap x) i) (norm_nonneg _))
  linarith only [h, h']

theorem Data.Admissible.inward {d : Data p m} [NeZero m]
    (hf : d.Admissible f) (hd : d.Valid) (x : Lift n) {z : Fast n}
    (hz : z ∈ d.product n) (i : Fin m) (hi : ‖z i‖ = d.radii i) :
    ⟪z i, (f (wrap x) z).2 i⟫_ℝ ≤ 0 := by
  have hz' : lengths z ≤ d.radii := by simpa [Data.product, balls] using hz
  have h := hd.1.metzler.row_mono hz' (i := i) hi
  rw [neg_mulVec, neg_mulVec, Pi.neg_apply, Pi.neg_apply, neg_le_neg_iff,
    Loss.D_mulVec _ d.radii, hd.balance] at h
  exact (hf.radial hd x hz i).trans (mul_nonpos_of_nonneg_of_nonpos
    (norm_nonneg _) (sub_nonpos.mpr h))

end DirectedFastSlow

end
