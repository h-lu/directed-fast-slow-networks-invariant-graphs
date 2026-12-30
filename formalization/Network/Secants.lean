module

public import Network.Tangent

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Finite-dimensional strict differentiability by compactness of moving
secants. A linear relation containing the limits need only be single-valued.
Surjectivity of its projection onto the first coordinate is proved here. -/

open Asymptotics

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {x : E}

theorem C1_of_strict (h : ∀ x, ∃ L, HasStrictFDerivAt (𝕜 := ℝ) g L x) :
    ContDiff ℝ 1 g := by
  have hd : Differentiable ℝ g := fun x => (h x).choose_spec.hasFDerivAt.differentiableAt
  refine contDiff_one_iff_fderiv.mpr ⟨hd,continuous_iff_continuousAt.mpr fun x =>
    Metric.continuousAt_iff'.mpr fun ε hε => ?_⟩
  obtain ⟨L,hL⟩ := h x
  let c : NNReal := ⟨ε/2,(half_pos hε).le⟩
  obtain ⟨s,hs,hg⟩ := hL.approximates_deriv_on_nhds (c := c) (Or.inr (half_pos hε))
  filter_upwards [eventually_eventually_nhds.mpr hs] with y hy
  have he := norm_fderiv_le_of_lipschitzOn ℝ hy hg.lipschitzOnWith
  rw [((hd y).hasFDerivAt.sub L.hasFDerivAt).fderiv] at he
  rw [dist_eq_norm_sub,hL.hasFDerivAt.fderiv]
  exact he.trans_lt (half_lt_self hε)

def SecantClosed (g : E → F) (x : E) (P : E → F → Prop) :=
  ∀ (a b : ℕ → E) (c : ℕ → ℝ) (v : E) (w : F),
    Tendsto a atTop (𝓝 x) → Tendsto b atTop (𝓝 x) →
    Tendsto (fun i => c i • (a i - b i)) atTop (𝓝 v) →
    Tendsto (fun i => c i • (g (a i) - g (b i))) atTop (𝓝 w) → P v w

variable {P : E → F → Prop} {K : ℝ}

theorem scaled_bound (h : ∀ a b, ‖g a - g b‖ ≤ K * ‖a-b‖)
    (a b : E) (c : ℝ) :
    ‖c • (g a - g b)‖ ≤ K * ‖c • (a-b)‖ := by
  rw [norm_smul,norm_smul,mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (h a b) (norm_nonneg _)

variable [FiniteDimensional ℝ F]

theorem SecantClosed.exists_value (h : SecantClosed g x P)
    (hg : ∀ a b, ‖g a - g b‖ ≤ K * ‖a-b‖) (v : E) : ∃ w, P v w := by
  obtain ⟨δ,hδ,hδ'⟩ := exists_seq_forall_of_frequently
    (show ∃ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t from eventually_mem_nhdsWithin.frequently)
  let a := fun i => x + δ i • v
  let c := fun i => (δ i)⁻¹
  have ha : Tendsto a atTop (𝓝 x) := by
    have ht := hδ.mono_right nhdsWithin_le_nhds
    simpa using (ht.smul (tendsto_const_nhds (x := v))).const_add x
  have hv (i) : c i • (a i - x) = v := by
    rw [show a i = x + δ i • v from rfl,add_sub_cancel_left]
    exact inv_smul_smul₀ (hδ' i).ne' _
  have hb (i) : c i • (g (a i) - g x) ∈ Metric.closedBall (0 : F) (K * ‖v‖) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    simpa only [hv] using scaled_bound hg (a i) x (c i)
  obtain ⟨w,_,φ,hφ,hw⟩ := (isCompact_closedBall _ _).tendsto_subseq
    (x := fun i => c i • (g (a i) - g x)) hb
  exact ⟨w,h (a ∘ φ) (fun _ => x) (c ∘ φ) v w (ha.comp hφ.tendsto_atTop)
    tendsto_const_nhds (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hv _).symm)) hw⟩

variable [FiniteDimensional ℝ E]

theorem SecantClosed.strict (h : SecantClosed g x P)
    (hg : ∀ a b, ‖g a - g b‖ ≤ K * ‖a-b‖)
    {L : E →L[ℝ] F} (hL : ∀ v w, P v w → L v = w) :
    HasStrictFDerivAt g L x := by
  rw [hasStrictFDerivAt_iff_isLittleO,isLittleO_iff]
  intro ε hε
  by_contra hn
  obtain ⟨z,hz,hz'⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  let a := fun i => (z i).1
  let b := fun i => (z i).2
  let c := fun i => ‖a i - b i‖⁻¹
  let u := fun i => c i • (a i - b i)
  let v := fun i => c i • (g (a i) - g (b i))
  have hbad (i) : ε * ‖a i - b i‖ < ‖g (a i) - g (b i) - L (a i - b i)‖ :=
    lt_of_not_ge (hz' i)
  have hpos (i) : 0 < ‖a i - b i‖ := by
    apply norm_pos_iff.mpr
    intro he
    have h' := hbad i
    rw [sub_eq_zero.mp he] at h'
    simp at h'
  have hu (i) : ‖u i‖ = 1 := by
    rw [show u i = c i • (a i - b i) from rfl,norm_smul,Real.norm_of_nonneg
      (inv_nonneg.mpr (hpos i).le),inv_mul_cancel₀ (hpos i).ne']
  have hv (i) : ε < ‖v i - L (u i)‖ := by
    unfold v u c
    rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hpos i).le),
      ← div_eq_inv_mul]
    exact (lt_div_iff₀ (hpos i)).mpr (hbad i)
  have hb (i) : (u i,v i) ∈ Metric.closedBall (0 : E × F) (max 1 K) := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,hu]
    have h' : ‖v i‖ ≤ K * ‖u i‖ := scaled_bound hg _ _ _
    rw [hu,mul_one] at h'
    exact max_le_max le_rfl h'
  obtain ⟨⟨p,q⟩,_,φ,hφ,hpq⟩ := (isCompact_closedBall _ _).tendsto_subseq
    (x := fun i => (u i,v i)) hb
  have hp : Tendsto (u ∘ φ) atTop (𝓝 p) := (continuous_fst.tendsto _).comp hpq
  have hq : Tendsto (v ∘ φ) atTop (𝓝 q) := (continuous_snd.tendsto _).comp hpq
  have ht := hz.comp hφ.tendsto_atTop
  have he := hL p q (h (a ∘ φ) (b ∘ φ) (c ∘ φ) p q
    ((continuous_fst.tendsto _).comp ht) ((continuous_snd.tendsto _).comp ht) hp hq)
  have hle : ε ≤ ‖q - L p‖ := ge_of_tendsto
    (hq.sub ((L.continuous.tendsto _).comp hp)).norm (Eventually.of_forall fun i => (hv _).le)
  rw [he,sub_self,norm_zero] at hle
  exact hε.not_ge hle

theorem SecantClosed.linear (h : SecantClosed g x P)
    (hg : ∀ a b, ‖g a - g b‖ ≤ K * ‖a-b‖)
    (ha : ∀ {v w v' w'}, P v w → P v' w' → P (v+v') (w+w'))
    (hs : ∀ (c : ℝ) {v w}, P v w → P (c • v) (c • w))
    (hu : ∀ {v w w'}, P v w → P v w' → w = w') :
    ∃ L, HasStrictFDerivAt (𝕜 := ℝ) g L x := by
  choose ℓ hℓ using h.exists_value hg
  let L : E →ₗ[ℝ] F :=
    { toFun := ℓ
      map_add' := fun v w => hu (hℓ _) (ha (hℓ v) (hℓ w))
      map_smul' := fun c v => hu (hℓ _) (hs c (hℓ v)) }
  exact ⟨LinearMap.toContinuousLinearMap L,h.strict hg fun v _ hw => hu (hℓ v) hw⟩

end DirectedFastSlow

end
