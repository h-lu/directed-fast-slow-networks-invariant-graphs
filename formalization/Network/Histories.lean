module

public import Network.Flow
public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Terminal phases and compactness of complete histories over a compact product. -/

variable {p m : ℕ} {n : Dims p m} {Z : Set (Fast n)} {f : Field n} {ε : ℝ}

namespace Extension

variable (e : Extension ε f Z)

theorem displacement (u : State n) (s : ℝ) (hs : 0 ≤ s) :
    ‖(e.flow u s).1 - u.1‖ ≤ e.R * s := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := 0) (b := s) (f := e.flow u) (f' := fun t => lifted e.g (e.flow u t))
    (fun _ _ => (e.flow_deriv _ _).hasDerivWithinAt)
    (fun _ _ => e.bound _) s (right_mem_Icc.mpr hs)
  rw [e.flow_zero, sub_zero] at h
  exact (norm_fst_le _).trans h

theorem reaches_lift (x : Lift n) (z : Fast n) (s : ℝ) (hs : 0 ≤ s) :
    ∃ a : Lift n, (e.flow (a,z) s).1 = x := by
  let D := Metric.closedBall x ((e.R : ℝ) * s)
  let g := fun a => x - ((e.flow (a,z) s).1 - a)
  have hg : Continuous g :=
    continuous_const.sub (((e.flow_cont_at_time s).comp
      (continuous_id.prodMk continuous_const)).fst.sub continuous_id)
  have hD : D.Nonempty := ⟨x, Metric.mem_closedBall_self (mul_nonneg e.R.coe_nonneg hs)⟩
  have hmaps : MapsTo g D D := by
    intro a _
    rw [Metric.mem_closedBall, dist_eq_norm]
    simpa [g, sub_right_comm x _ x, norm_sub_rev a] using e.displacement (a,z) s hs
  obtain ⟨a, _, ha⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (isCompact_closedBall _ _) (convex_closedBall _ _) hD hg.continuousOn hmaps
  change x - ((e.flow (a,z) s).1 - a) = a at ha
  exact ⟨a, by simpa using (sub_eq_iff_eq_add.mp ha).symm⟩

theorem past_iff (u : State n) : HasPast ε f Z u ↔ ∀ t ≤ 0, e.flow u t ∈ tube Z := by
  constructor
  · rintro ⟨y, rfl, hy, hz⟩ t ht
    rw [← e.agree_of_past hy hz t ht]
    exact hz t ht
  · intro hz
    exact ⟨e.flow u, e.flow_zero u, e.flow_solves hz, hz⟩

theorem past_all (hf : Forward ε f Z) (u : State n) :
    HasPast ε f Z u ↔ ∀ t, e.flow u t ∈ tube Z := by
  rw [e.past_iff]
  refine ⟨fun h t => ?_, fun h t _ => h t⟩
  rcases le_total t 0 with ht | ht
  · exact h t ht
  · exact e.flow_forward hf (by simpa using h 0 le_rfl) t ht

theorem past_shift (hf : Forward ε f Z) {u : State n} (hu : HasPast ε f Z u) (t : ℝ) :
    HasPast ε f Z (e.flow u t) := by
  rw [e.past_all hf]
  intro s
  rw [← e.flow_add]
  exact (e.past_all hf u).mp hu _

include e in
theorem closed_past (hz : IsClosed Z) : IsClosed {u | HasPast ε f Z u} := by
  simp_rw [e.past_iff]
  rw [ofPred_forall]
  apply isClosed_iInter
  intro t
  rw [ofPred_forall]
  exact isClosed_iInter fun _ => (closed_tube hz).preimage (e.flow_cont_at_time t)

include e in
theorem past_translate {u : State n} {d : Lift n} (hd : wrap d = 0) :
    HasPast ε f Z (u + (d, 0)) ↔ HasPast ε f Z u := by
  simp only [e.past_iff, e.flow_translate _ hd, tube, mem_ofPred_eq, Prod.snd_add, add_zero]

include e in
theorem past_same_phase {x y : Lift n} (h : wrap x = wrap y) (z : Fast n) :
    HasPast ε f Z (x, z) ↔ HasPast ε f Z (y, z) := by
  have hd : wrap (x - y) = 0 := by simp only [wrap_sub, h, sub_self]
  simpa only [Prod.mk_add_mk, add_sub_cancel, add_sub_cancel_left, add_zero,
    add_comm y (x - y), sub_add_cancel] using e.past_translate (u := (y,z)) hd

include e in
theorem exists_past (hf : Forward ε f Z) (hc : IsCompact Z) (hn : Z.Nonempty)
    (x : Lift n) : ∃ z, HasPast ε f Z (x,z) := by
  let C := fun t : ℝ => Z ∩ {z | e.flow (x,z) t ∈ tube Z}
  have hclosed (t) : IsClosed {z | e.flow (x,z) t ∈ tube Z} :=
    (closed_tube hc.isClosed).preimage
      ((e.flow_cont_at_time t).comp (continuous_const.prodMk continuous_id))
  have hcomp (t) : IsCompact (C t) := hc.inter_right (hclosed t)
  have hmono : Monotone C := by
    intro t s hts z hz
    refine ⟨hz.1, ?_⟩
    have h := e.flow_forward hf (u := e.flow (x,z) t) hz.2 (s-t) (sub_nonneg.mpr hts)
    rw [← e.flow_add, add_sub_cancel] at h
    exact h
  have hne (t) : (C t).Nonempty := by
    obtain ⟨z, hz⟩ := hn
    rcases le_total 0 t with ht | ht
    · exact ⟨z, hz, e.flow_forward hf (u := (x,z)) hz t ht⟩
    obtain ⟨a, ha⟩ := e.reaches_lift x z (-t) (neg_nonneg.mpr ht)
    have hu := e.flow_forward hf (u := (a,z)) hz (-t) (neg_nonneg.mpr ht)
    refine ⟨(e.flow (a,z) (-t)).2, hu, ?_⟩
    change e.flow (x, (e.flow (a,z) (-t)).2) t ∈ tube Z
    rw [← ha, Prod.mk.eta, ← e.flow_add, neg_add_cancel, e.flow_zero]
    exact hz
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    (fun i j => ⟨min i j, hmono (min_le_left i j), hmono (min_le_right i j)⟩) hne hcomp
    (fun t => (hcomp t).isClosed)
  exact ⟨z, (e.past_all hf _).mpr fun t => (mem_iInter.mp hz t).2⟩

end Extension

end DirectedFastSlow

end
