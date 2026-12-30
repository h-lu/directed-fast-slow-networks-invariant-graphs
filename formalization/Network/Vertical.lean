module

public import Network.LinearBarrier
public import Network.GraphC1

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! The derivative of the vertical error along a genuine lifted trajectory. -/

variable {p m : ℕ} {n : Dims p m} {b : Bounds p m}
  {Z : Set (Fast n)} {f : Field n} {ψ : Graph n} {S : Matrix (Fin m) (Fin p) ℝ}

def slopeMap (ψ : Graph n) (x : Lift n) : Lift n →L[ℝ] Fast n :=
  fderiv ℝ (fun a => ψ (wrap a)) x

theorem GraphC1.hasFDerivAt (hc : GraphC1 ψ) (x : Lift n) :
    HasFDerivAt (fun a => ψ (wrap a)) (slopeMap ψ x) x :=
  (ContDiff.hasStrictFDerivAt hc one_ne_zero).hasFDerivAt

theorem GraphC1.ray_limit (hc : GraphC1 ψ) (x v : Lift n) :
    Tendsto (fun δ : ℝ => δ⁻¹ • (ψ (wrap (x + δ • v)) - ψ (wrap x)))
      (𝓝[>] 0) (𝓝 (slopeMap ψ x v)) := by
  simpa only [inv_inv] using ((hc.hasFDerivAt x).lim v (c := fun δ : ℝ => δ⁻¹)
    (tendsto_norm_atTop_atTop.comp tendsto_inv_nhdsGT_zero))

theorem cont_lengths : Continuous (lengths (n := n)) :=
  continuous_pi (fun i => (continuous_apply i).norm)

theorem lengths_smul (c : ℝ) (v : Fast n) : lengths (c • v) = |c| • lengths v := by
  ext i
  simp [lengths,norm_smul]

theorem slowSize_smul (c : ℝ) (v : Lift n) : slowSize (c • v) = |c| • slowSize v := by
  ext i
  simp [slowSize,norm_smul]

theorem LiftSlope.deriv (hs : LiftSlope S ψ) (hc : GraphC1 ψ) (x v : Lift n) :
    lengths (slopeMap ψ x v) ≤ S *ᵥ slowSize v := by
  apply le_of_tendsto ((cont_lengths.tendsto _).comp (hc.ray_limit x v))
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  change 0 < δ at hδ
  simp only [Function.comp_apply,lengths_smul]
  apply (smul_le_smul_of_nonneg_left (hs (x + δ • v) x) (abs_nonneg δ⁻¹)).trans
  rw [add_sub_cancel_left,slowSize_smul,mulVec_smul,smul_smul,abs_inv,
    inv_mul_cancel₀ (abs_pos.mpr hδ.ne').ne',one_smul]

def deviation (ψ : Graph n) (u : State n) : Fast n := u.2 - ψ (wrap u.1)

def deviationRate (ψ : Graph n) (u v : State n) : Fast n := v.2 - slopeMap ψ u.1 v.1

theorem GraphC1.deviation_deriv (hc : GraphC1 ψ) {y : ℝ → State n} {v : State n} {t : ℝ}
    (h : HasDerivAt y v t) :
    HasDerivAt (fun r => deviation ψ (y r)) (deviationRate ψ (y t) v) t := by
  have hx : HasDerivAt (fun r => (y r).1) v.1 t :=
    (ContinuousLinearMap.fst ℝ (Lift n) (Fast n)).hasFDerivAt.comp_hasDerivAt t h
  have hz : HasDerivAt (fun r => (y r).2) v.2 t :=
    (ContinuousLinearMap.snd ℝ (Lift n) (Fast n)).hasFDerivAt.comp_hasDerivAt t h
  exact hz.fun_sub ((hc.hasFDerivAt _).comp_hasDerivAt t hx)

theorem Invariant.graph_equation (hi : Invariant 1 f ψ) (hc : GraphC1 ψ) (x : Lift n) :
    deviationRate ψ (graphPoint ψ x) (lifted f (graphPoint ψ x)) = 0 := by
  obtain ⟨y,hy,hd,he⟩ := hi.2 x
  have hg : (fun r => deviation ψ (y r)) = fun _ => 0 := funext fun r => sub_eq_zero.mpr (he r)
  have h := hc.deviation_deriv (hd.hasDerivAt 0)
  rw [hg,hy] at h
  simpa only [graphPoint,velocity,one_smul,Prod.mk.eta] using h.unique (hasDerivAt_const _ _)

theorem vertical_slow (hZ : Convex ℝ Z) (hf : b.OnProduct Z f)
    {u v : State n} (hu : u ∈ tube Z) (hv : v ∈ tube Z) (he : u.1 = v.1) :
    slowSize ((lifted f u).1 - (lifted f v).1) ≤ b.U *ᵥ lengths (u.2 - v.2) := by
  intro a
  let w := (lifted f u).1 a - (lifted f v).1 a
  obtain ⟨y,hy,heq⟩ := inner_mvt (convex_tube hZ) hu hv (fun z => (lifted f z).1 a)
    (fun _ hz => hf.1.diffF hz a) w
  have hU := (hf.2.2 y hy).2.2.2.2.2
  have h : ‖w‖ ^ 2 ≤ ‖w‖ * (b.U *ᵥ lengths (u.2 - v.2)) a := by
    rw [← real_inner_self_eq_norm_sq,heq,block_F (hf.1.diff hy)]
    simp only [Prod.fst_sub,he,sub_self,Pi.zero_apply,map_zero,Finset.sum_const_zero,zero_add]
    rw [inner_sum,mulVec,dotProduct,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (le_abs_self _).trans (clm_inner_bound (hU a i) w _)
  change ‖w‖ ≤ _
  rcases (norm_nonneg w).eq_or_lt with hw|hw
  · rw [← hw,mulVec,dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_nonneg ((norm_nonneg _).trans (hU a i)) (norm_nonneg ((u.2 - v.2) i))
  · rw [sq] at h
    exact le_of_mul_le_mul_left h hw

theorem InProduct.deviation_bound (hZ : Convex ℝ Z) (hb : b.Valid)
    (hs : Nonneg S) (hf : b.OnProduct Z f) (hi : InProduct 1 f Z ψ)
    (hc : GraphC1 ψ) (hl : LiftSlope S ψ) {u : State n} (hu : u ∈ tube Z) (i) :
    ⟪deviation ψ u i, deviationRate ψ u (lifted f u) i⟫_ℝ ≤
      errors ψ u i * ((-b.H S) *ᵥ errors ψ u) i := by
  let v := graphPoint ψ u.1
  have hv : v ∈ tube Z := hi.2 _
  have hF := vertical_slow hZ hf hu hv rfl
  have hD := (hl.deriv hc u.1 _).trans (mulVec_mono hs hF)
  have hfast := fast_difference hZ hf.1 hb.1 hf.2.2 hu hv i
  have he : slowSize (u-v).1 = 0 := by ext a; simp [slowSize,v,graphPoint]
  rw [he,mulVec_zero,Pi.zero_apply,zero_add] at hfast
  have hg : (lifted f v).2 - slopeMap ψ u.1 (lifted f v).1 = 0 :=
    hi.1.graph_equation hc _
  have hrate : deviationRate ψ u (lifted f u) =
      ((lifted f u).2 - (lifted f v).2) -
        slopeMap ψ u.1 ((lifted f u).1 - (lifted f v).1) := by
    rw [deviationRate,map_sub,sub_sub_sub_comm,hg,sub_zero]
  rw [hrate,Pi.sub_apply,Pi.sub_apply,inner_sub_right,sub_eq_add_neg,
    Bounds.H,neg_sub,sub_eq_add_neg (S * b.U),add_comm (S * b.U),add_mulVec,
    Pi.add_apply,← mulVec_mulVec,mul_add]
  apply add_le_add hfast
  exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hD i) (norm_nonneg _)))

theorem InProduct.vertical (hb : b.Valid) (hs : Nonneg S)
    {z : Fast n} {r : Fin m → ℝ} (hf : b.OnProduct (balls z r) f)
    (hi : InProduct 1 f (balls z r) ψ) (hc : GraphC1 ψ) (hl : LiftSlope S ψ)
    (s) (ht : 0 ≤ s) (y) (hy : Solves 1 f (Icc 0 s) y) (h₀ : y 0 ∈ tube (balls z r)) :
    errors ψ (y s) ≤ b.propagator S s *ᵥ errors ψ (y 0) := by
  obtain ⟨e⟩ := exists_extension 1 hf.1 (compact_balls _ _)
  let u := e.flow (y 0)
  have hu (t) (h : 0 ≤ t) : u t ∈ tube (balls z r) := e.flow_forward hf.2.1 h₀ t h
  rw [e.represents hf.2.1 hy h₀ (right_mem_Icc.mpr ht),Bounds.propagator_eq]
  let X := fun t => errors ψ (u t)
  let d := fun t i => 2 * ⟪deviation ψ (u t) i, deviationRate ψ (u t) (lifted f (u t)) i⟫_ℝ
  have hx : errors ψ (y 0) = X 0 := by simp [X,u]
  rw [hx]
  refine (hb.H_metzler hs).norm_comparison (X := X) (d := d) ht
    (fun _ _ _ => norm_nonneg _) ?_ ?_
  · intro t h i
    have h' := e.flow_deriv (y 0) t
    rw [e.on_tube (hu _ h.1),velocity,one_smul,Prod.mk.eta] at h'
    exact (hasDerivAt_pi.mp (hc.deviation_deriv h') i).norm_sq
  · intro t h i
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hi.deviation_bound (convex_balls _ _) hb hs hf hc hl (hu t h.1) i) zero_le_two

theorem Bounds.Valid.regularity [NeZero m] (hb : b.Valid) (hp : b.Passes) (ho : b.Ordered)
    (r : Fin m → ℝ) (hr : ∀ i, 0 < r i) (n : Dims p m) (z : Fast n) (f : Field n)
    (hf : b.OnProduct (balls z r) f) : RegularityEstimate b b.least 1 (balls z r) f := by
  obtain ⟨_,_,_,_,h⟩ := hb.existence hp r hr n z
  obtain ⟨ψ,hi,_⟩ := h f hf
  have hs := hb.least_stable hp ho
  have hl := hi.lift_slope hb hs hf
  have hc := hi.graph_C1 hb (hb.iter_bounded hp ho) hf hl
  exact ⟨ψ,hi,hl.lip,hc,hl.torus,hi.vertical hb hs.1.1 hf hc hl⟩

theorem Data.Valid.regularity [NeZero m] {d : Data p m} (hd : d.Valid)
    (hp : d.bounds.Passes) (ho : d.bounds.Ordered)
    (n : Dims p m) (f : Field n) (hf : d.Admissible f) :
    RegularityEstimate d.bounds d.bounds.least d.ε (d.product n) f := by
  simpa only [RegularityEstimate,inProduct_rescale,solves_rescale,Data.product] using
    hd.bounds_valid.regularity hp ho d.radii hd.radii_pos n 0 _ (hf.fast_product hd)

end DirectedFastSlow

end
