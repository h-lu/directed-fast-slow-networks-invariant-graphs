module

public import Network.CausalDerivative

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Uniqueness of a variational history with its terminal slow vector
specified. This uses the derivative of the actual extended field, evaluated
on the graph, and holds at a critical component. -/

variable {p m : ℕ} {n : Dims p m} {b : Bounds p m}
  {Z : Set (Fast n)} {f : Field n} {V x : ℝ → State n}

namespace Bounds

theorem var_pair (hb : b.Valid) (hf : b.OnProduct Z f) {y : State n} (hy : y ∈ tube Z)
    (u : State n) (j : Vertex p m) :
    sizes u j * (b.damping j * sizes u j - (b.influence *ᵥ sizes u) j) ≤
      signV j * pairings u (-(fderiv ℝ (lifted f) y u)) j := by
  have hd := hf.1.diff hy
  rw [influence,fromBlocks_mulVec]
  cases j with
  | inl a =>
    have h := slow_variation hd (hf.2.2 y hy) u a
    simp only [damping_slow,zero_mul,zero_sub,signV_slow,neg_one_mul,pairings,Sum.elim_inl,
      Prod.fst_neg,Pi.neg_apply,inner_neg_right,mul_neg,derivative_F hd,neg_neg]
    exact neg_le.mp h
  | inr i =>
    have h := fast_variation hd hb.1 (hf.2.2 y hy) u i
    rw [neg_mulVec,Pi.neg_apply,Loss.D_mulVec] at h
    simp only [damping_fast,signV_fast,one_mul,pairings,Sum.elim_inr,Prod.snd_neg,
      Pi.neg_apply,inner_neg_right,derivative_G hd]
    change ‖u.2 i‖ * (b.loss.γ i * ‖u.2 i‖ -
        ((b.V *ᵥ slowSize u.1) i + (b.loss.B *ᵥ lengths u.2) i)) ≤ _
    unfold lengths at h ⊢
    linarith only [h]

theorem mask_propagate (e : Extension 1 f Z) (hf : b.OnProduct Z f)
    (hx : ∀ t ≥ 0, x t ∈ tube Z)
    (hd : ∀ t ≥ 0, HasDerivAt V (-(fderiv ℝ (lifted e.g) (x t) (V t))) t)
    (v : Vertex p m) (h₀ : b.mask v n (V 0) = 0) {T : ℝ} (hT : 0 ≤ T) :
    b.mask v n (V T) = 0 := by
  let P := b.mask v n
  let A := fun t => fderiv ℝ (lifted e.g) (x t)
  have hder (t) (ht : 0 ≤ t) :
      HasDerivAt (fun s => P (V s)) (-(P (A t (V t)))) t := by
    rw [← map_neg]
    exact P.hasFDerivAt.comp_hasDerivAt t (hd t ht)
  have hle (t) (ht : t ∈ Ico 0 T) :
      ‖-(P (A t (V t)))‖ ≤ (‖P‖ * (e.K : ℝ)) * ‖P (V t)‖ + 0 := by
    have h : P (A t (V t)) = P (A t (P (V t))) := by
      simp only [A,e.deriv_eq (hx t ht.1)]
      exact mask_deriv hf (hx t ht.1) v _
    rw [norm_neg,h,add_zero,mul_assoc]
    exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (norm_fderiv_le_of_lipschitz ℝ e.lip) (norm_nonneg _))) (norm_nonneg _))
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun t => P (V t)) (f' := fun t => -(P (A t (V t)))) (δ := 0)
    (fun t ht => (hder t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hder t ht.1).hasDerivWithinAt)
    (by simp [P,h₀]) hle T (right_mem_Icc.mpr hT)
  rw [gronwallBound_ε0_δ0] at h
  exact norm_le_zero_iff.mp h

theorem var_unique [NeZero m] (e : Extension 1 f Z) (hb : b.Valid) (ht : b.IterBounded)
    (hf : b.OnProduct Z f) (hx : ∀ t ≥ 0, x t ∈ tube Z)
    (hd : ∀ t ≥ 0, HasDerivAt V (-(fderiv ℝ (lifted e.g) (x t) (V t))) t)
    (hg : b.Controlled V) (h₀ : (V 0).1 = 0) : V 0 = 0 := by
  let dV := fun t => -(fderiv ℝ (lifted e.g) (x t) (V t))
  have hp : b.Pairing V dV := by
    intro t h j
    unfold dV
    rw [e.deriv_eq (hx t h)]
    exact var_pair hb hf (hx t h) _ _
  have hz (v : Vertex p m) : ∀ t ≥ 0, sizes (V t) v = 0 := by
    induction v using b.before_wf.induction with
    | h v ih =>
      intro t ht'
      have hz₀ : b.mask v n (V 0) = 0 := by
        rw [mask_zero]
        intro j hj
        by_cases hv : b.Reaches v j
        · cases j with
          | inl a => simp [sizes,slowSize,h₀]
          | inr i => exact initial_fast hb ht hd hp hg (v := v) ih h₀ ⟨hv,hj⟩
        · exact ih j ⟨hj,hv⟩ 0 le_rfl
      exact (b.mask_zero _ _).mp (mask_propagate e hf hx hd v hz₀ ht') v (Reaches.refl b v)
  exact Prod.ext h₀ (funext fun i => norm_eq_zero.mp (hz (.inr i) 0 le_rfl))

end Bounds

end DirectedFastSlow

end
