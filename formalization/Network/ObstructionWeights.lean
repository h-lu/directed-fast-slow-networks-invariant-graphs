module

public import Network.ComponentWeights
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! A failed component supplies strict inequalities for a compact range
of exponential weights, robust under one small loss in all coefficients. -/

variable {p m : ℕ}

namespace Bounds

variable {b : Bounds p m} {v : Vertex p m} {w : Vertex p m → ℝ} {τ a : ℝ}

def FailsAt (b : Bounds p m) (v : Vertex p m) : Prop :=
  b.Mixed v ∧ ∀ y, 0 < sa (b.W v y)

theorem fails_of_not_passes (hn : ¬ b.Passes) : ∃ v, b.FailsAt v := by
  unfold Passes at hn
  obtain ⟨v,hv⟩ := not_forall.mp hn
  obtain ⟨hm,he⟩ := not_imp.mp hv
  refine ⟨v,hm,fun y => lt_of_not_ge fun hy => he ⟨y,?_⟩⟩
  simpa [rates,hm] using hy

def excess (b : Bounds p m) (τ a : ℝ) (w : Vertex p m → ℝ) (j : Vertex p m) : ℝ :=
  (1-τ) * (w ᵥ* b.influence) j - (b.damping j + τ - signV j * a) * w j

def StrictWeight (b : Bounds p m) (v : Vertex p m) (τ a : ℝ) (w : Vertex p m → ℝ) : Prop :=
  b.Supported v w ∧ ∀ j ∈ b.scc v, 0 < b.excess τ a w j

theorem excess_continuous {X : Type} [TopologicalSpace X] {T A : X → ℝ}
    {W : X → Vertex p m → ℝ} (hT : Continuous T) (hA : Continuous A)
    (hW : ∀ j, Continuous (fun x => W x j)) (j : Vertex p m) :
    Continuous (fun x => b.excess (T x) (A x) (W x) j) := by
  have hc : Continuous (fun x => (W x ᵥ* b.influence) j) := by
    unfold vecMul dotProduct
    exact continuous_finsetSum _ (fun k _ => (hW k).mul continuous_const)
  unfold excess
  exact ((continuous_const.sub hT).mul hc).sub
    (((continuous_const.add hT).sub (continuous_const.mul hA)).mul (hW j))

theorem Valid.strict_at (hb : b.Valid) (hf : b.FailsAt v) (a : ℝ) :
    ∃ w, b.StrictWeight v 0 a w := by
  obtain ⟨w,hw,he⟩ := hb.left_weight v a
  refine ⟨w,hw,fun j hj => ?_⟩
  rw [excess, he j hj]
  linarith only [mul_pos (hf.2 a) (hw.pos j hj)]

theorem open_strict (b : Bounds p m) (v) :
    IsOpen {x : ℝ × ℝ | ∃ w, b.StrictWeight v x.2 x.1 w} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨w,hw,hpos⟩
  have hh : ∀ᶠ z : ℝ × ℝ in 𝓝 x, ∀ j : b.scc v, 0 < b.excess z.2 z.1 w j := by
    apply eventually_all.mpr
    intro j
    have hc : Continuous (fun z : ℝ × ℝ => b.excess z.2 z.1 w j) :=
      excess_continuous (W := fun _ => w) continuous_snd continuous_fst
        (fun _ => continuous_const) _
    exact (hc.tendsto x).eventually (lt_mem_nhds (hpos j j.property))
  exact mem_of_superset hh (fun z hz => ⟨w,hw,fun j hj => hz ⟨j,hj⟩⟩)

def maxRate (b : Bounds p m) := (∑ i, b.loss.γ i) + 1

theorem Valid.rate_bound (hb : b.Valid) (i) (ht : τ ≤ 1) :
    b.loss.γ i + τ ≤ b.maxRate :=
  add_le_add (Finset.single_le_sum (f := b.loss.γ) (fun j _ => (hb.1.1 j).le)
    (Finset.mem_univ i)) ht

theorem Valid.robust_failure (hb : b.Valid) (hf : b.FailsAt v) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
      ∀ a ∈ Icc 0 b.maxRate, ∃ w, b.StrictWeight v τ a w := by
  obtain ⟨U,V,_,hV,hU,h0,hsub⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := b.maxRate)) (isCompact_singleton (x := (0 : ℝ)))
    (open_strict b v) (fun z hz => by
      change ∃ w, b.StrictWeight v z.2 z.1 w
      rw [show z.2 = 0 from hz.2]
      exact hb.strict_at hf _)
  obtain ⟨τ,hτ,hτ1,hτV⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    (eventually_nhdsWithin_of_eventually_nhds
      ((gt_mem_nhds zero_lt_one).and (hV.mem_nhds (h0 (mem_singleton 0)))))).exists
  exact ⟨τ,hτ,hτ1,fun a ha => hsub (show (a,τ) ∈ U ×ˢ V from ⟨hU ha,hτV⟩)⟩

theorem StrictWeight.margin (h : b.StrictWeight v τ a w) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ j ∈ b.scc v, μ * w j ≤ b.excess τ a w j := by
  have hh : ∀ᶠ μ : ℝ in 𝓝[>] 0, ∀ j : b.scc v, μ * w j < b.excess τ a w j := by
    apply eventually_all.mpr
    intro j
    have hc : Continuous (fun μ : ℝ => μ * w j) := continuous_id.mul continuous_const
    exact hc.continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (by simpa using h.2 j j.property))
  obtain ⟨μ,hμ,hm⟩ := (eventually_mem_nhdsWithin.and hh).exists
  exact ⟨μ,hμ,fun j hj => (hm ⟨j,hj⟩).le⟩

theorem StrictWeight.perturb (h : b.StrictWeight v τ a w) :
    ∃ η : ℝ, 0 < η ∧ b.StrictWeight v τ a (fun j => (1 + η*signV j) * w j) := by
  let W := fun η : ℝ => fun j => (1 + η * signV j) * w j
  have h0 : W 0 = w := by funext j; simp [W]
  have hc (j) : Continuous (fun η => W η j) :=
    (continuous_const.add (continuous_id.mul continuous_const)).mul continuous_const
  have hh : ∀ᶠ η : ℝ in 𝓝[>] 0,
      ∀ j : b.scc v, 0 < W η j ∧ 0 < b.excess τ a (W η) j := by
    apply eventually_all.mpr
    intro j
    have hd : Continuous (fun η => b.excess τ a (W η) j) :=
      excess_continuous continuous_const continuous_const hc _
    exact ((hc j).continuousWithinAt.tendsto.eventually
      (lt_mem_nhds (by rw [h0]; exact h.1.pos j j.property))).and
      (hd.continuousWithinAt.tendsto.eventually
        (lt_mem_nhds (by rw [h0]; exact h.2 j j.property)))
  obtain ⟨η,hη,hm⟩ := (eventually_mem_nhdsWithin.and hh).exists
  refine ⟨η,hη,⟨fun j hj => (hm ⟨j,hj⟩).1, fun j hj => ?_⟩, fun j hj => (hm ⟨j,hj⟩).2⟩
  rw [h.1.off _ hj,mul_zero]

end Bounds

end DirectedFastSlow

end
