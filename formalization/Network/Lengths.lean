module

public import Network.Comparison
public import Network.Graph
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! From the derivative bounds on the product to differential inequalities
for all blocks together. Smooth lengths avoid differentiating the norm at zero. -/

variable {p m : ℕ} {n : Dims p m} {b : Bounds p m} {Z : Set (Fast n)} {f : Field n}

def sizes (v : State n) : Vertex p m → ℝ := Sum.elim (slowSize v.1) (lengths v.2)

def pairings (v w : State n) : Vertex p m → ℝ :=
  Sum.elim (fun a => ⟪v.1 a, w.1 a⟫_ℝ) (fun i => ⟪v.2 i, w.2 i⟫_ℝ)

def smoothSizes (δ : ℝ) (v : State n) (j : Vertex p m) : ℝ :=
  Real.sqrt (sizes v j ^ 2 + δ ^ 2)

def smoothRates (δ : ℝ) (v w : State n) (j : Vertex p m) : ℝ :=
  pairings v w j / smoothSizes δ v j

theorem sizes_nonneg (v : State n) : 0 ≤ sizes v := by
  rintro (a|i) <;> exact norm_nonneg _

theorem sizes_le_smooth (δ : ℝ) (v : State n) : sizes v ≤ smoothSizes δ v :=
  fun _ => Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

theorem smooth_le {δ : ℝ} (hδ : 0 ≤ δ) (v : State n) (j) :
    smoothSizes δ v j ≤ sizes v j + δ := by
  have h : 0 ≤ sizes v j := sizes_nonneg v _
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg h hδ,by nlinarith only [mul_nonneg h hδ]⟩

theorem sizes_deriv {v : ℝ → State n} {w : State n} {t : ℝ} (h : HasDerivAt v w t)
    (j : Vertex p m) : HasDerivAt (fun r => sizes (v r) j ^ 2) (2 * pairings (v t) w j) t := by
  cases j with
  | inl a => exact (slow_row_deriv h a).norm_sq
  | inr i => exact (fast_row_deriv h i).norm_sq

theorem smooth_deriv {δ : ℝ} (hδ : 0 < δ) {v : ℝ → State n} {w : State n} {t : ℝ}
    (h : HasDerivAt v w t) (j : Vertex p m) :
    HasDerivAt (fun r => smoothSizes δ (v r) j) (smoothRates δ (v t) w j) t := by
  have hsq : 0 < sizes (v t) j ^ 2 + δ ^ 2 := by positivity
  have h' := ((sizes_deriv h j).add_const (δ^2)).sqrt hsq.ne'
  rwa [mul_div_mul_left _ _ (two_ne_zero (α := ℝ))] at h'

theorem sizes_smooth_ineq (hb : b.Valid) {v w : State n} {δ : ℝ} (hδ : 0 < δ)
    (j : Vertex p m)
    (h : sizes v j * (b.damping j * sizes v j - (b.influence *ᵥ sizes v) j) ≤
      signV j * pairings v w j) :
    b.damping j * smoothSizes δ v j - (b.influence *ᵥ smoothSizes δ v) j -
      b.damping j * δ ≤ signV j * smoothRates δ v w j := by
  have hsq : smoothSizes δ v j ^ 2 = sizes v j ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
  have hδ' : δ ≤ smoothSizes δ v j :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have hB : (b.influence *ᵥ sizes v) j * sizes v j ≤
      (b.influence *ᵥ smoothSizes δ v) j * smoothSizes δ v j :=
    mul_le_mul (mulVec_mono hb.nonneg (sizes_le_smooth δ v) j) (sizes_le_smooth δ v j)
      (sizes_nonneg v j) (mulVec_nonneg hb.nonneg ((sizes_nonneg v).trans
        (sizes_le_smooth δ v)) j)
  have hd := mul_le_mul_of_nonneg_left hδ' (mul_nonneg (Comparison.damp_nonneg hb j) hδ.le)
  rw [smoothRates, ← mul_div_assoc]
  apply (le_div_iff₀ (hδ.trans_le hδ')).mpr
  linarith only [h,hB,hd,congrArg (b.damping j * ·) hsq]

theorem diff_pairing (hZ : Convex ℝ Z) (hb : b.Valid) (hf : b.OnProduct Z f)
    {x y : State n} (hx : x ∈ tube Z) (hy : y ∈ tube Z) (j : Vertex p m) :
    sizes (x-y) j * (b.damping j * sizes (x-y) j - (b.influence *ᵥ sizes (x-y)) j) ≤
      signV j * pairings (x-y) (-(velocity 1 f x - velocity 1 f y)) j := by
  rw [Bounds.influence, fromBlocks_mulVec]
  cases j with
  | inl a =>
    have h := slow_difference hZ hf.1 hf.2.2 hx hy a
    simp only [Bounds.damping_slow, zero_mul, zero_sub, signV_slow, neg_one_mul, pairings,
      Sum.elim_inl, velocity, one_smul, Prod.fst_neg, Prod.fst_sub, Pi.neg_apply,
      Pi.sub_apply, inner_neg_right, neg_neg, mul_neg]
    exact neg_le.mp h
  | inr i =>
    have h := fast_difference hZ hf.1 hb.1 hf.2.2 hx hy i
    rw [neg_mulVec, Pi.neg_apply, Loss.D_mulVec] at h
    simp only [Bounds.damping_fast, signV_fast, one_mul, pairings, Sum.elim_inr,
      velocity, Prod.snd_neg, Prod.snd_sub, Pi.neg_apply, Pi.sub_apply, inner_neg_right]
    change ‖(x-y).2 i‖ * (b.loss.γ i * ‖(x-y).2 i‖ -
      ((b.V *ᵥ slowSize (x-y).1) i + (b.loss.B *ᵥ lengths (x-y).2) i)) ≤
      -⟪(x-y).2 i, (lifted f x).2 i - (lifted f y).2 i⟫_ℝ
    unfold lengths at h ⊢
    linarith only [h]

variable {s : ℝ} {r : Fin m → ℝ} {z : Fast n} {y u : ℝ → State n}

theorem Segment.reverse_deriv {ε : ℝ} (hy : Segment ε f Z s y)
    (t : ℝ) (ht : t ∈ Icc 0 s) : HasDerivAt (fun a => y (s-a)) (-velocity ε f (y (s-t))) t := by
  have ht' : s-t ∈ Icc 0 s := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  simpa only [Function.comp_def, neg_smul, one_smul] using
    (hy (s-t) ht').2.scomp t ((hasDerivAt_id' t).const_sub s)

theorem balls_diam {w v : Fast n} (hw : w ∈ balls z r) (hv : v ∈ balls z r) (i) :
    ‖w i - v i‖ ≤ 2 * ‖r‖ := by
  have hri : r i ≤ ‖r‖ := (le_abs_self _).trans (norm_le_pi_norm r i)
  have h₁ : ‖w i - z i‖ ≤ ‖r‖ := (hw i).trans hri
  have h₂ : ‖v i - z i‖ ≤ ‖r‖ := (hv i).trans hri
  rw [← sub_sub_sub_cancel_right (w i) (v i) (z i),two_mul]
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)

theorem lengths_comparison (hb : b.Valid) (hf : b.OnProduct (balls z r) f)
    (hs : 0 ≤ s) (hy : Segment 1 f (balls z r) s y) (hu : Segment 1 f (balls z r) s u)
    (he : (y s).1 = (u s).1) :
    ∃ h : Comparison b (2*‖r‖+1), h.s = s ∧ sizes (y s - u s) ≤ h.X 0 := by
  let δ := Real.exp (-s)
  have hδ : 0 < δ := Real.exp_pos _
  let v := fun t => y (s-t) - u (s-t)
  let w := fun t => -(velocity 1 f (y (s-t)) - velocity 1 f (u (s-t)))
  have hder (t) (ht : t ∈ Icc 0 s) : HasDerivAt v (w t) t := by
    simpa only [v, w, neg_sub_neg, neg_sub] using
      (hy.reverse_deriv t ht).fun_sub (hu.reverse_deriv t ht)
  have ht' (t) (ht : t ∈ Icc 0 s) : s-t ∈ Icc 0 s :=
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  refine ⟨⟨s,hs,fun t => smoothSizes δ (v t),fun t => smoothRates δ (v t) (w t),
    fun t _ => (sizes_nonneg _).trans (sizes_le_smooth _ _), ?_, ?_,
    fun t ht => smooth_deriv hδ (hder t ht), ?_⟩,rfl,?_⟩
  · intro a
    simp [smoothSizes, v, sizes, slowSize, he, Real.sqrt_sq hδ.le, δ]
  · intro t ht i
    apply (smooth_le hδ.le _ _).trans
    have hd : δ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
    exact add_le_add (balls_diam (w := (y (s-t)).2) (v := (u (s-t)).2)
      (z := z) (r := r) (hy _ (ht' t ht)).1 (hu _ (ht' t ht)).1 i) hd
  · intro t ht j
    exact sizes_smooth_ineq hb hδ j (diff_pairing (convex_balls _ _) hb hf
      (hy _ (ht' t ht)).1 (hu _ (ht' t ht)).1 j)
  · change sizes (y s - u s) ≤ smoothSizes δ (v 0)
    rw [show v 0 = y s - u s by simp [v]]
    exact sizes_le_smooth _ _

theorem Bounds.Valid.terminal_bound [NeZero m] (hb : b.Valid) (hp : b.Passes)
    (r : Fin m → ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : Dims p m, ∀ z : Fast n, ∀ f : Field n,
      b.OnProduct (balls z r) f → TerminalBound 1 f (balls z r) C c := by
  obtain ⟨C,c,hC,hc,h⟩ := Comparison.terminal hb hp (2*‖r‖+1)
  refine ⟨C,c,hC,hc,fun n z f hf s hs y u hy hu he => ?_⟩
  obtain ⟨a,ha,hX⟩ := lengths_comparison hb hf hs hy hu he
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC.le (Real.exp_pos _).le)).mpr
  intro i
  have h' := h a (.inr i)
  rw [ha] at h'
  exact (hX (.inr i)).trans h'

end DirectedFastSlow

end
