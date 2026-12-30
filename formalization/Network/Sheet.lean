module

public import Network.Driven
public import Network.Flow

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Complete trajectories in a continuous invariant graph. A C¹ extension on the
compact graph suffices even for graphs extending outside the prescribed product. -/

variable {p m : ℕ} {n : Dims p m} {f : Field n} {ε : ℝ} {ψ : Graph n} {Z : Set (Fast n)}

structure OnGraph (ε : ℝ) (f : Field n) (ψ : Graph n) (y : ℝ → State n) : Prop where
  solves : Solves ε f univ y
  stays : ∀ t, (y t).2 = ψ (wrap (y t).1)

theorem Extension.graph_flow (e : Extension ε f Z) (hi : Invariant ε f ψ)
    (hZ : ∀ x, ψ x ∈ Z) (x : Lift n) :
    OnGraph ε f ψ (e.flow (x,ψ (wrap x))) := by
  obtain ⟨y,h0,hy,hg⟩ := hi.2 x
  have ht (s) : y s ∈ tube Z := by
    change (y s).2 ∈ Z
    rw [hg]
    exact hZ _
  have he : y = e.flow (x,ψ (wrap x)) := by
    rw [← h0]
    funext s
    rcases le_total s 0 with h|h
    · exact e.agree_of_past (hy.mono (subset_univ _)) (fun t _ => ht t) s h
    · exact e.agree (hy.mono (subset_univ (Icc 0 s))) rfl
        (fun t _ _ => ht t) (right_mem_Icc.mpr h)
  rw [← he]
  exact ⟨hy,hg⟩

theorem Invariant.graph_extension (hi : Invariant ε f ψ)
    (hf : AnalyticOnNhd ℝ (lifted f) univ) : Nonempty (Extension ε f (range ψ)) := by
  have hc := (compact_phase n).image hi.1
  rw [image_univ] at hc
  exact exists_extension ε ⟨univ,isOpen_univ,subset_univ _,hf.contDiffOn uniqueDiffOn_univ⟩ hc

theorem OnGraph.stationary {y : ℝ → State n} (hg : OnGraph ε f ψ y)
    (hi : Invariant ε f ψ) (hf : AnalyticOnNhd ℝ (lifted f) univ)
    {u : State n} (h : Tendsto y atTop (𝓝 u)) :
    velocity ε f u = 0 := by
  obtain ⟨e⟩ := hi.graph_extension hf
  have he : y = e.flow (y 0) := by
    have ht (t) : y t ∈ tube (range ψ) := ⟨_,(hg.stays t).symm⟩
    funext s
    rcases le_total s 0 with hs|hs
    · exact e.agree_of_past (hg.solves.mono (subset_univ _)) (fun t _ => ht t) s hs
    · exact e.agree (hg.solves.mono (subset_univ (Icc 0 s))) rfl
        (fun t _ _ => ht t) (right_mem_Icc.mpr hs)
  have hlim (s : ℝ) : e.flow u s = u := by
    have ht := ((e.flow_cont_at_time s).tendsto u).comp h
    have hq := h.comp (tendsto_atTop_add_const_right atTop s tendsto_id)
    apply tendsto_nhds_unique ht
    apply hq.congr'
    filter_upwards with t
    change y (t+s) = e.flow (y t) s
    rw [congrFun he (t+s),congrFun he t,e.flow_add]
  have ht : u ∈ tube (range ψ) := by
    have hx := (hi.1.comp (continuous_wrap.comp continuous_fst)).tendsto u |>.comp h
    exact ⟨_,tendsto_nhds_unique (hx.congr' (Eventually.of_forall fun r => (hg.stays r).symm))
      ((continuous_snd.tendsto u).comp h)⟩
  have hd := e.flow_deriv u 0
  rw [e.flow_zero,e.on_tube ht, show e.flow u = fun _ => u from funext hlim] at hd
  exact hd.unique (hasDerivAt_const _ _)

namespace Example

variable {q : ℕ} [NeZero q] {ζ : ℝ}

def Orient (ζ : ℝ) := ζ = 1 ∨ ζ = -1

theorem Orient.cancel (hz : Orient ζ) {ι : Type} (a : ι → ℝ) : ζ • ζ • a = a := by
  rcases hz with rfl|rfl <;> simp

def phase (ζ : ℝ) (y : ℝ → State (uniform p m q)) (t : ℝ) :=
  ζ • slowVal (y t).1

def height (ζ : ℝ) (j : Fin q) (c : Fin m → ℝ)
    (y : ℝ → State (uniform p m q)) (t : ℝ) :=
  ζ • (fastVal j (y t).2 - c)

variable {f : Field (uniform p m q)} {ψ : Graph (uniform p m q)}
  {y : ℝ → State (uniform p m q)}

theorem graph_height_bound (hi : Invariant ε f ψ) (hg : OnGraph ε f ψ y)
    (ζ : ℝ) (j : Fin q) (c : Fin m → ℝ) :
    ∃ B : ℝ, ∀ t i, |height ζ j c y t i| ≤ B := by
  have hc : Continuous (fun u => ζ • (fastVal j (ψ u) - c)) :=
    (((cont_fastVal j).continuous.comp hi.1).sub (continuous_const (y := c))).const_smul ζ
  obtain ⟨B,hB⟩ := (compact_phase _).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨B,fun t i => ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_le_pi_norm _ _).trans ?_
  rw [height,hg.stays]
  exact hB _ (mem_univ _)

theorem recover_lift (hz : Orient ζ) (y : ℝ → State (uniform p m q)) (t) :
    ofSlow m q (ζ • phase ζ y t) = (y t).1 := by
  apply slowVal_injective
  rw [slowVal_ofSlow,phase,hz.cancel]

theorem graph_limit (hz : Orient ζ) (hi : Invariant ε f ψ) (hg : OnGraph ε f ψ y)
    {x : Fin p → ℝ} (ht : Tendsto (phase ζ y) atTop (𝓝 x)) :
    ∃ w : State (uniform p m q), Tendsto y atTop (𝓝 w) ∧ ζ • slowVal w.1 = x := by
  let r := ofSlow m q (ζ • x)
  have hx : Tendsto (fun t => (y t).1) atTop (𝓝 r) := by
    apply (((cont_ofSlow m q).continuous.tendsto _).comp (ht.const_smul ζ)).congr'
    exact Eventually.of_forall (recover_lift hz y)
  refine ⟨(r, ψ (wrap r)),hx.prodMk_nhds ?_,?_⟩
  · exact (((hi.1.comp continuous_wrap).tendsto _).comp hx).congr'
      (Eventually.of_forall fun t => (hg.stays t).symm)
  · exact hz.cancel x

end Example

end DirectedFastSlow

end
