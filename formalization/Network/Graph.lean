module

public import Network.Histories

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Passage from a two-trajectory comparison to a graph.
The auxiliary flow is used to extend the time parametrization at both endpoints. -/

variable {p m : ℕ} {n : Dims p m} {Z : Set (Fast n)} {f : Field n} {ε C c : ℝ}

/-- A segment of a trajectory with a derivative on both sides at its endpoints. -/
def Segment (ε : ℝ) (f : Field n) (Z : Set (Fast n)) (s : ℝ) (y : ℝ → State n) : Prop :=
  ∀ t ∈ Icc 0 s, y t ∈ tube Z ∧ HasDerivAt y (velocity ε f (y t)) t

/-- Comparison at a common lifted terminal phase. Neither curve need lie on a graph. -/
def TerminalBound (ε : ℝ) (f : Field n) (Z : Set (Fast n)) (C c : ℝ) : Prop :=
  ∀ s ≥ 0, ∀ y w, Segment ε f Z s y → Segment ε f Z s w →
    (y s).1 = (w s).1 → ‖(y s).2 - (w s).2‖ ≤ C * Real.exp (-c * s)

theorem HasPast.mem {u : State n} (hu : HasPast ε f Z u) : u ∈ tube Z := by
  obtain ⟨y,rfl,_,hy⟩ := hu
  exact hy 0 le_rfl

theorem InProduct.past {ψ : Graph n} (h : InProduct ε f Z ψ) (x : Lift n) :
    HasPast ε f Z (x, ψ (wrap x)) := by
  obtain ⟨y,h0,hy,hψ⟩ := h.1.2 x
  refine ⟨y,h0,hy.mono (subset_univ _),fun t _ => ?_⟩
  change (y t).2 ∈ Z
  rw [hψ t]
  exact h.2 _

theorem exp_decay (C : ℝ) (hc : 0 < c) :
    Tendsto (fun s : ℝ => C * Real.exp (-c * s)) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hc)
  simpa only [neg_mul, Function.comp_def, id_eq, mul_zero] using h.const_mul C

namespace Extension

variable (e : Extension ε f Z)

theorem segment {s : ℝ} {u : State n} (hz : ∀ t ∈ Icc 0 s, e.flow u t ∈ tube Z) :
    Segment ε f Z s (e.flow u) := by
  intro t ht
  exact ⟨hz t ht, by rw [← e.on_tube (hz t ht)]; exact e.flow_deriv u t⟩

include e in
theorem end_segment (s : ℝ) {u : State n} (hu : HasPast ε f Z u) :
    ∃ y, Segment ε f Z s y ∧ y s = u := by
  refine ⟨e.flow (e.flow u (-s)), e.segment ?_, by rw [← e.flow_add, neg_add_cancel, e.flow_zero]⟩
  intro t ht
  rw [← e.flow_add]
  exact (e.past_iff u).mp hu _ (by linarith [ht.2])

include e in
theorem unique_past (hcmp : TerminalBound ε f Z C c) (hc : 0 < c)
    {u v : State n} (hu : HasPast ε f Z u) (hv : HasPast ε f Z v)
    (he : u.1 = v.1) : u.2 = v.2 := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine ge_of_tendsto (exp_decay C hc) ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  obtain ⟨y,hy,ey⟩ := e.end_segment s hu
  obtain ⟨w,hw,ew⟩ := e.end_segment s hv
  simpa only [ey, ew] using hcmp s hs y w hy hw (by rw [ey,ew,he])

include e in
theorem continuous_past_graph (hZ : IsCompact Z) {ψ : Graph n}
    (hψ : ∀ u : State n, u.2 = ψ (wrap u.1) ↔ HasPast ε f Z u) :
    Continuous ψ := by
  obtain ⟨K,hK,hcov⟩ := compact_cover n
  rw [continuous_iff_isClosed]
  intro S hS
  let U := K ×ˢ (Z ∩ S) ∩ {u | HasPast ε f Z u}
  have hU : IsCompact U :=
    (hK.prod (hZ.inter_right hS)).inter_right (e.closed_past hZ.isClosed)
  have he : ψ ⁻¹' S = (fun u : State n => wrap u.1) '' U := by
    ext x
    constructor
    · intro hx
      obtain ⟨u,hu,rfl⟩ := hcov x
      have hp := (hψ (u, ψ (wrap u))).mp rfl
      exact ⟨(u, ψ (wrap u)), ⟨⟨hu, hp.mem, hx⟩, hp⟩, rfl⟩
    · rintro ⟨u, ⟨⟨_,_,hu⟩,hp⟩, rfl⟩
      change ψ (wrap u.1) ∈ S
      rw [← (hψ u).mpr hp]
      exact hu
  rw [he]
  exact (hU.image (continuous_wrap.comp continuous_fst)).isClosed

include e in
theorem graph_from_comparison (hf : Forward ε f Z) (hZ : IsCompact Z) (hn : Z.Nonempty)
    (hcmp : TerminalBound ε f Z C c) (hc : 0 < c) :
    ∃ ψ, InProduct ε f Z ψ ∧
      (∀ φ, InProduct ε f Z φ → φ = ψ) ∧
      (∀ u, u.2 = ψ (wrap u.1) ↔ HasPast ε f Z u) ∧
      ∀ s ≥ 0, ∀ y, Solves ε f (Icc 0 s) y → y 0 ∈ tube Z →
        ‖errors ψ (y s)‖ ≤ C * Real.exp (-c * s) := by
  choose ψ hψ using fun x => e.exists_past hf hZ hn (shortest x)
  have hp (x : Lift n) : HasPast ε f Z (x, ψ (wrap x)) :=
    (e.past_same_phase (wrap_shortest (wrap x)) _).mp (hψ _)
  have hiff (u : State n) : u.2 = ψ (wrap u.1) ↔ HasPast ε f Z u := by
    constructor
    · intro he
      have h := hp u.1
      rw [← he] at h
      exact h
    · intro h
      exact e.unique_past hcmp hc h (hp _) rfl
  refine ⟨ψ, ⟨⟨e.continuous_past_graph hZ hiff, fun x => ?_⟩, fun x => (hψ x).mem⟩,
    fun φ hφ => ?_, hiff, fun s hs y hy h0 => ?_⟩
  · let u : State n := (x, ψ (wrap x))
    refine ⟨e.flow u, e.flow_zero _, e.flow_solves (fun t _ => (e.past_all hf u).mp (hp x) t),
      fun t => (hiff _).mpr (e.past_shift hf (hp x) t)⟩
  · funext x
    obtain ⟨u,rfl⟩ := wrap_surjective x
    exact (hiff _).mpr (hφ.past u)
  · obtain ⟨w,hw,ew⟩ := e.end_segment s (hp (y s).1)
    have he := e.represents hf hy h0 (right_mem_Icc.mpr hs)
    have hseg : Segment ε f Z s (e.flow (y 0)) :=
      e.segment fun t ht => e.flow_forward hf h0 t ht.1
    have h := hcmp s hs _ w hseg hw (by rw [← he,ew])
    rw [← he, ew] at h
    rw [errors, norm_lengths]
    exact h

end Extension

end DirectedFastSlow

end
