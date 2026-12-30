module

public import Network.Existence
public import Network.Cone
public import Network.Stability

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! The sharp block slope bound for lifted histories, obtained by comparison
on the whole past. All lengths are genuine block norms. -/

variable {ι κ : Type} [Fintype κ] {t : ℝ}

theorem mulVec_deriv {x : ℝ → κ → ℝ} {v : κ → ℝ} (h : ∀ j, HasDerivAt (fun s => x s j) (v j) t)
    (A : Matrix ι κ ℝ) (i) :
    HasDerivAt (fun s => (A *ᵥ x s) i) ((A *ᵥ v) i) t := by
  exact HasDerivAt.fun_sum (A := fun j s => A i j * x s j)
    (A' := fun j => A i j * v j) fun j _ => (h j).const_mul _

theorem Metzler.past [DecidableEq κ] [Nonempty κ] {M : Matrix κ κ ℝ}
    (hm : Metzler M) (hs : sa M < 0) {y y' : ℝ → κ → ℝ} {T : ℝ}
    (hbound : ∃ C, ∀ t ≤ T, ∀ i, -C ≤ y t i)
    (hder : ∀ t ≤ T, ∀ i, HasDerivAt (fun s => y s i) (y' t i) t)
    (hle : ∀ t ≤ T, M *ᵥ y t ≤ y' t) : 0 ≤ y T := by
  obtain ⟨r,hr,hd⟩ := hm.strict_weight hs
  refine past_nonneg hr (fun i => neg_pos.mpr (hd i)) hbound hder ?_
  intro t ht a _ h i he
  have hl := hm.row_mono h (i := i) he.symm
  rw [mulVec_smul,Pi.smul_apply,smul_eq_mul] at hl
  rw [neg_mul_neg]
  exact hl.trans (hle t ht i)

variable {p m : ℕ} {b : Bounds p m} {S : Matrix (Fin m) (Fin p) ℝ}
  {n : Dims p m} {δ : ℝ} {f : Field n} {Z : Set (Fast n)}

theorem Bounds.Riccati.action (hs : b.Riccati S) (X : Fin p → ℝ) (Y : Fin m → ℝ) :
    (-b.H S) *ᵥ (S *ᵥ X - Y) =
      b.loss.D *ᵥ Y - b.V *ᵥ X - S *ᵥ (b.A *ᵥ X + b.U *ᵥ Y) := by
  rw [H,neg_mulVec,sub_mulVec,mulVec_sub,mulVec_sub,mulVec_mulVec,hs.2,add_mulVec,
    add_mulVec,mulVec_add,← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec]
  abel

theorem Bounds.Valid.shift [NeZero m] (hb : b.Valid) (hs : b.LeastStable S) :
    ∃ r : Fin m → ℝ, (∀ i, 0 < r i) ∧ (-b.H S) *ᵥ r = -b.loss.γ := by
  let R := -b.H S
  have hm := hb.H_metzler hs.1.1
  have hu := (isUnit_iff_isUnit_det _).mp (hm.unit_of_stable hs.2.2)
  let r := R⁻¹ *ᵥ (-b.loss.γ)
  have he : R *ᵥ r = -b.loss.γ := by
    unfold r
    rw [mulVec_mulVec,
      mul_nonsing_inv _ hu,one_mulVec]
  refine ⟨r,hm.positive_of_mulVec_neg hs.2.2 ?_,he⟩
  rw [he]
  exact fun i => neg_neg_of_pos (hb.1.1 i)

open Bounds

theorem smooth_neg (δ : ℝ) (v w : State n) (j) :
    smoothRates δ v (-w) j = -smoothRates δ v w j := by
  cases j <;> simp [smoothRates,pairings,neg_div]

theorem slope_velocity (hb : b.Valid) (hs : b.Riccati S)
    {v w : State n} (hδ : 0 < δ) {r : Fin m → ℝ} (hr : (-b.H S) *ᵥ r = -b.loss.γ)
    (h : ∀ j, sizes v j * (b.damping j * sizes v j - (b.influence *ᵥ sizes v) j) ≤
      signV j * pairings v (-w) j) :
    (-b.H S) *ᵥ (S *ᵥ sl (smoothSizes δ v) - fa (smoothSizes δ v) + δ • r) ≤
      S *ᵥ sl (smoothRates δ v w) - fa (smoothRates δ v w) := by
  let X := sl (smoothSizes δ v)
  let Y := fa (smoothSizes δ v)
  have h₁ : -(b.A *ᵥ X + b.U *ᵥ Y) ≤ sl (smoothRates δ v w) := by
    intro a
    have he := sizes_smooth_ineq hb hδ _ (h (.inl a))
    rw [damping_slow,zero_mul,zero_sub,zero_mul,sub_zero,influence,fromBlocks_mulVec,
      signV_slow,smooth_neg,neg_one_mul,neg_neg] at he
    exact he
  have h₂ : b.loss.D *ᵥ Y - b.V *ᵥ X - δ • b.loss.γ ≤ -fa (smoothRates δ v w) := by
    intro i
    have he := sizes_smooth_ineq hb hδ _ (h (.inr i))
    rw [damping_fast,influence,fromBlocks_mulVec,signV_fast,smooth_neg,one_mul] at he
    change b.loss.γ i * Y i - ((b.V *ᵥ X) i + (b.loss.B *ᵥ Y) i) - b.loss.γ i * δ ≤ _ at he
    rw [Pi.sub_apply,Pi.sub_apply,Loss.D_mulVec,Pi.smul_apply,smul_eq_mul,Pi.neg_apply]
    unfold fa
    linarith only [he]
  have h₃ := mulVec_mono hs.1 h₁
  rw [mulVec_neg] at h₃
  rw [mulVec_add,hs.action,mulVec_smul,hr,smul_neg]
  change b.loss.D *ᵥ Y - b.V *ᵥ X - S *ᵥ (b.A *ᵥ X + b.U *ᵥ Y) + -(δ • b.loss.γ) ≤ _
  rw [sub_eq_add_neg (S *ᵥ _)]
  refine le_trans (le_of_eq ?_) (add_le_add h₃ h₂)
  abel

theorem smooth_at_zero (v : State n) :
    Tendsto (fun δ => smoothSizes δ v) (𝓝[>] 0) (𝓝 (sizes v)) := by
  have hc : Continuous (fun δ => smoothSizes δ v) :=
    continuous_pi fun i => Continuous.sqrt (continuous_const.add (continuous_id.pow 2))
  have he : smoothSizes 0 v = sizes v := by
    funext j
    simp [smoothSizes,Real.sqrt_sq (show 0 ≤ sizes v j from sizes_nonneg v j)]
  exact he ▸ hc.continuousWithinAt.tendsto (x := 0)

theorem slope_history [NeZero m] (hb : b.Valid) (hs : b.LeastStable S)
    {v w : ℝ → State n} (hd : ∀ t ≤ 0, HasDerivAt v (w t) t)
    {B : ℝ} (hB : ∀ t ≤ 0, ∀ i, lengths (v t).2 i ≤ B)
    (h : ∀ t ≤ 0, ∀ j, sizes (v t) j *
      (b.damping j * sizes (v t) j - (b.influence *ᵥ sizes (v t)) j) ≤
        signV j * pairings (v t) (-(w t)) j) :
    lengths (v 0).2 ≤ S *ᵥ slowSize (v 0).1 := by
  obtain ⟨r,hr,he⟩ := hb.shift hs
  let X := fun δ t => smoothSizes δ (v t)
  let Y := fun δ t => S *ᵥ sl (X δ t) - fa (X δ t) + δ • r
  have hδ (δ : ℝ) (hδ : 0 < δ) : 0 ≤ Y δ 0 := by
    let dX := fun t => smoothRates δ (v t) (w t)
    let dY := fun t => S *ᵥ sl (dX t) - fa (dX t)
    refine (hb.H_metzler hs.1.1).past hs.2.2 (y' := dY)
      ⟨B+δ,?_⟩ ?_ (fun t ht => slope_velocity hb hs.1 hδ he (h t ht))
    · intro t ht i
      have hx : 0 ≤ sl (X δ t) :=
        fun a => (sizes_nonneg (v t) (.inl a)).trans (sizes_le_smooth δ (v t) _)
      have hy : fa (X δ t) i ≤ B + δ :=
        (smooth_le hδ.le (v t) (.inr i)).trans (add_le_add_left (hB t ht i) _)
      have hz : 0 ≤ (S *ᵥ sl (X δ t)) i := mulVec_nonneg hs.1.1 hx i
      change _ ≤ (S *ᵥ sl (X δ t)) i - fa (X δ t) i + δ * r i
      linarith only [hy,hz,mul_pos hδ (hr i)]
    · intro t ht i
      have hdX (a) : HasDerivAt (fun s => sl (X δ s) a) (sl (dX t) a) t :=
        smooth_deriv hδ (hd t ht) (.inl a)
      exact ((mulVec_deriv hdX S i).fun_sub (smooth_deriv hδ (hd t ht) (.inr i))).add_const _
  have hX := smooth_at_zero (v 0)
  have hsl : Tendsto (fun δ => sl (X δ 0)) (𝓝[>] 0) (𝓝 (slowSize (v 0).1)) :=
    tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mp hX (.inl a)
  have hfa : Tendsto (fun δ => fa (X δ 0)) (𝓝[>] 0) (𝓝 (lengths (v 0).2)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp hX (.inr i)
  have hc : Continuous (fun u => S *ᵥ u) := continuous_const.matrix_mulVec continuous_id
  have hr' : Tendsto (fun δ : ℝ => δ • r) (𝓝[>] 0) (𝓝 ((0:ℝ) • r)) :=
    (continuous_id.smul continuous_const).continuousWithinAt.tendsto
  have ht := (((hc.tendsto _).comp hsl).sub hfa).add hr'
  simp only [zero_smul,add_zero] at ht
  exact sub_nonneg.mp (ge_of_tendsto ht (eventually_mem_nhdsWithin.mono hδ))

def LiftSlope (S : Matrix (Fin m) (Fin p) ℝ) (ψ : Graph n) : Prop :=
  ∀ x y : Lift n, lengths (ψ (wrap x) - ψ (wrap y)) ≤ S *ᵥ slowSize (x-y)

theorem InProduct.lift_slope [NeZero m] (hb : b.Valid) (hs : b.LeastStable S)
    {z : Fast n} {r : Fin m → ℝ} (hf : b.OnProduct (balls z r) f)
    {ψ : Graph n} (hi : InProduct 1 f (balls z r) ψ) : LiftSlope S ψ := by
  intro x y
  obtain ⟨u,hu,hu',hu''⟩ := hi.1.2 x
  obtain ⟨v,hv,hv',hv''⟩ := hi.1.2 y
  have h₁ (t) : (u t).2 ∈ balls z r := (hu'' t).symm ▸ hi.2 _
  have h₂ (t) : (v t).2 ∈ balls z r := (hv'' t).symm ▸ hi.2 _
  have h := slope_history hb hs (v := fun t => u t - v t) (B := 2*‖r‖)
    (fun t _ => (hu'.hasDerivAt t).fun_sub (hv'.hasDerivAt t))
    (fun t _ i => balls_diam (h₁ t) (h₂ t) i)
    (fun t _ => diff_pairing (convex_balls z r) hb hf
      (x := u t) (y := v t) (h₁ t) (h₂ t))
  rw [hu,hv] at h
  exact h

theorem LiftSlope.torus {ψ : Graph n} (h : LiftSlope S ψ) (x y) :
    lengths (ψ x - ψ y) ≤ S *ᵥ distances x y := by
  obtain ⟨u,v,rfl,rfl,he⟩ := lift_pair x y
  rw [← he]
  exact h u v

def matLin {p m : ℕ} (S : Matrix (Fin m) (Fin p) ℝ) :
    (Fin p → ℝ) →L[ℝ] (Fin m → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' S)

theorem slope_norm {z : Fast n} {x : Fin p → ℝ} (h : lengths z ≤ S *ᵥ x) :
    ‖z‖ ≤ ‖matLin S‖ * ‖x‖ := by
  apply le_trans _ ((matLin S).le_opNorm x)
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  exact (h i).trans ((le_abs_self _).trans (norm_le_pi_norm (matLin S x) i))

theorem LiftSlope.lip {ψ : Graph n} (h : LiftSlope S ψ) : GraphLip ψ := by
  refine ⟨‖matLin S‖,norm_nonneg _,fun x y => ?_⟩
  rw [norm_lengths]
  exact slope_norm (h.torus x y)

theorem LiftSlope.bound {ψ : Graph n} (h : LiftSlope S ψ) (x y : Lift n) :
    ‖ψ (wrap x) - ψ (wrap y)‖ ≤ ‖matLin S‖ * ‖x-y‖ := by
  simpa only [norm_slowSize] using slope_norm (h x y)

end DirectedFastSlow

end
