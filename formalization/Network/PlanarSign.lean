module

public import Network.PlanarAngles
public import Network.Shooting
public import Network.GraphTransport

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Real and imaginary signs of the fast variables on the actual graph.
The real-part estimate holds for all phase histories in the product. -/

namespace Example

variable {p m : ℕ} {d : Data p m} {σ : ℝ} {x : Fin p → ℝ}
  {z : Fast (uniform p m 2)} {ψ : Graph (uniform p m 2)}
  {y : ℝ → State (uniform p m 2)}

theorem plane_real_lower (hd : d.Valid) (hs : PlaneSize d σ) (x)
    (hz : z ∈ d.product _) (i) :
    -d.loss.γ i * fastVal 0 z i + (along d σ x *ᵥ fastVal 0 z) i ≤ planeG d σ x z i 0 := by
  have hb := zero_balls.mp hz
  have he (j) : skew (d.loss.B i j) (phaseSum σ (edge d i j) x) * z j 1 ≤
      mass d i j * σ * d.radii j := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul ((skew_abs _ _).trans (phaseSum_abs hs.small.1 (edge_nn hd i j) x))
      ((PiLp.norm_apply_le _ _).trans (hb j)) (abs_nonneg _)
      ((abs_nonneg _).trans (phaseSum_abs hs.small.1 (edge_nn hd i j) x))
  have herr := (Finset.sum_le_sum (s := Finset.univ) (fun j _ => he j)).trans (hs.margin i)
  have hf := mul_le_mul_of_nonneg_left (direct_range (hd.2.2.1 i).le (hs.force_angle hd x i)).1 hd.2.1.le
  simp only [planeG,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,sum_get,spin_fst,
    axis_fst,axis_snd,mul_one,mul_zero,sub_zero,Finset.sum_sub_distrib,
    mulVec,dotProduct,along,of_apply,fastVal]
  linarith only [herr,hf]

theorem plane_im_lower (hd : d.Valid) (hs : PlaneSize d σ)
    (hx : Sector x) (hz : 0 ≤ fastVal 0 z) (i) :
    -d.loss.γ i * fastVal 1 z i + (along d σ x *ᵥ fastVal 1 z) i ≤ planeG d σ x z i 1 := by
  simp only [planeG,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,sum_get,spin_snd,
    axis_fst,axis_snd,mul_one,mul_zero,zero_add,mulVec,dotProduct,along,of_apply,fastVal]
  apply le_add_of_le_of_nonneg
  · apply add_le_add_right
    exact Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (mul_nonneg
      (skew_nn (hd.1.2.1 i j) (phaseSum_nn hs.small.1 (edge_nn hd i j) hx) (hs.edge_angle hd x i j))
      (hz j))
  · exact mul_nonneg hd.2.1.le (skew_nn (hd.2.2.1 i).le
      (phaseSum_nn hs.small.1 (force_nn hd i) hx) (hs.force_angle hd x i))

variable [NeZero m]

theorem plane_comparison (hd : d.Valid) (hs : PlaneSize d σ)
    (hi : InProduct d.ε (planeField d σ) (d.product _) ψ) (hg : OnGraph d.ε (planeField d σ) ψ y)
    (k : Fin 2) (T : ℝ) (hl : ∀ t ≤ T, ∀ i,
      -d.loss.γ i * fastVal k (y t).2 i + (along d σ (slowVal (y t).1) *ᵥ fastVal k (y t).2) i ≤
        planeG d σ (slowVal (y t).1) (y t).2 i k) :
    0 ≤ fastVal k (y T).2 := by
  obtain ⟨B,hB⟩ := graph_height_bound hi.1 hg 1 k 0
  simp only [height,sub_zero,one_smul] at hB
  refine past_nonneg (y := fun t => fastVal k (y t).2)
    (y' := fun t i => planeG d σ (slowVal (y t).1) (y t).2 i k)
    hd.radii_pos (fun i => mul_pos hd.2.1 (hd.2.2.1 i))
    ⟨B,fun t _ i => (abs_le.mp (hB t i)).1⟩ ?_ ?_
  · intro t _ i
    have h := fast_deriv (hg.solves.hasDerivAt t) k i
    simpa only [velocity,fastVal,plane_fast] using h
  · intro t ht a ha hY i he
    exact (contact_lower hd ha hY i he (N := along d σ (slowVal (y t).1))
      (fun j _ => (hs.along_range hd _ i j).1) (fun j => (hs.along_range hd _ i j).2)).trans
      (hl t ht i)

theorem plane_sign (hd : d.Valid) (hs : PlaneSize d σ)
    (hi : InProduct d.ε (planeField d σ) (d.product _) ψ)
    (hg : OnGraph d.ε (planeField d σ) ψ y) : PastSign (phase 1 y) (height 1 1 0 y) := by
  have hr (T) : 0 ≤ fastVal 0 (y T).2 :=
    plane_comparison hd hs hi hg 0 T (fun t _ =>
      plane_real_lower hd hs _ (by rw [hg.stays]; exact hi.2 _))
  intro T hT
  simp only [phase,one_smul] at hT
  simp only [height,one_smul,sub_zero]
  exact plane_comparison hd hs hi hg 1 T (fun t ht => plane_im_lower hd hs (hT t ht) (hr t))

/-- Every sufficiently small perturbation in the positive diagonal slow
direction has a history in the positive phase sector with nonnegative
imaginary parts. Time in this conclusion runs backwards. -/
theorem plane_past (hd : d.Valid) (hs : PlaneSize d σ)
    (hi : InProduct d.ε (planeField d σ) (d.product _) ψ)
    (e : Extension d.ε (planeField d σ) (d.product _))
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < topPhase) (t : ℝ) (ht : 0 ≤ t) :
    let u := e.flow (graphPoint ψ (δ • ofSlow m 2 1)) (-t)
    0 ≤ slowVal u.1 ∧ 0 ≤ fastVal 1 u.2 := by
  obtain ⟨u,hg,_,_,_,T,_,hx,hT⟩ := shoot hd hs.small (ζ := 1) (Or.inl rfl)
    (plane_slow _ _) hi.1 (plane_global hd hs.small) (fun _ hg => plane_sign hd hs hi hg)
    hδ.le hδ' (fun h => (hδ.ne' h).elim)
  have hsol : Solves d.ε (planeField d σ) (Iic 0) (fun s => u (T+s)) := by
    intro s _
    have h := (hg.solves.hasDerivAt (T+s)).scomp s ((hasDerivAt_id' s).const_add T)
    simpa only [Function.comp_def,one_smul] using h.hasDerivWithinAt (s := Iic 0)
  have hmem (s : ℝ) (_ : s ≤ 0) : u (T+s) ∈ tube (d.product (uniform p m 2)) := by
    change (u (T+s)).2 ∈ d.product (uniform p m 2)
    rw [hg.stays]
    exact hi.2 _
  have he : (u T).1 = δ • ofSlow m 2 1 := by
    apply slowVal_injective
    funext a
    have h := hT a (mem_univ _)
    simp only [phase,one_smul] at h
    change slowVal _ a = δ * (1 : Fin p → ℝ) a
    simpa using h
  have hu : u T = graphPoint ψ (δ • ofSlow m 2 1) := by
    rw [← he,graphPoint,← hg.stays,Prod.mk.eta]
  have h := e.agree_of_past hsol hmem (-t) (neg_nonpos.mpr ht)
  rw [add_zero,hu] at h
  dsimp only
  rw [← h]
  have hle : T + -t ≤ T := add_le_of_nonpos_right (neg_nonpos.mpr ht)
  have hX := hx _ hle
  have hY := plane_sign hd hs hi hg _ (fun s h => hx s (h.trans hle))
  simp only [phase,height,one_smul,sub_zero] at hX hY
  exact ⟨fun a => (hX a).1,hY⟩

end Example

end DirectedFastSlow

end
