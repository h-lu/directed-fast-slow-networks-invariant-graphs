module

public import Network.Differences

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Periods, shortest representatives and a compact set covering the torus. -/

variable {p m : ℕ} {n : Dims p m}

theorem period_pos : 0 < 2 * Real.pi := by positivity

local instance : Fact (0 < 2 * Real.pi) := ⟨period_pos⟩

theorem compact_phase (n : Dims p m) : IsCompact (univ : Set (Phase n)) := isCompact_univ

@[simp] theorem wrap_zero : wrap (0 : Lift n) = 0 := by
  funext a j
  exact AddCircle.coe_zero _

@[simp] theorem wrap_add (x y : Lift n) : wrap (x + y) = wrap x + wrap y := by
  funext a j
  exact AddCircle.coe_add _ _ _

@[simp] theorem wrap_sub (x y : Lift n) : wrap (x - y) = wrap x - wrap y := by
  funext a j
  exact AddCircle.coe_sub _ _ _

theorem continuous_wrap : Continuous (wrap (n := n)) := by
  refine continuous_pi fun a => continuous_pi fun j => ?_
  exact (AddCircle.continuous_mk' _).comp
    ((PiLp.continuous_apply 2 (fun _ : Fin (n.k a) => ℝ) j).comp (continuous_apply a))

theorem continuous_distances (y : Phase n) : Continuous (fun x => distances x y) := by
  refine continuous_pi fun a => Continuous.sqrt (continuous_finsetSum _ fun j _ => ?_)
  exact (((continuous_apply j).comp (continuous_apply a)).dist continuous_const).pow _

theorem shortest_coord (x : AddCircle (2 * Real.pi)) :
    ∃ z : ℝ, (↑z : AddCircle (2 * Real.pi)) = x ∧ ‖z‖ = ‖x‖ := by
  obtain ⟨y⟩ := x
  let r := 2 * Real.pi
  let k := round (r⁻¹ * y)
  refine ⟨y - k * r, ?_, ?_⟩
  · have h : (↑((k : ℝ) * r) : AddCircle r) = 0 :=
      (AddCircle.coe_eq_zero_iff r).mpr ⟨k, zsmul_eq_mul _ _⟩
    rw [AddCircle.coe_sub, h, sub_zero]
    rfl
  · exact (Real.norm_eq_abs _).trans (AddCircle.norm_eq _).symm

/-- One shortest lift of each phase. No continuity of the choice is needed. -/
def shortest (x : Phase n) : Lift n :=
  fun a => WithLp.toLp 2 fun j => (shortest_coord (x a j)).choose

@[simp] theorem wrap_shortest (x : Phase n) : wrap (shortest x) = x := by
  funext a j
  exact (shortest_coord _).choose_spec.1

theorem wrap_surjective : Function.Surjective (wrap (n := n)) := fun x => ⟨_, wrap_shortest x⟩

theorem shortest_distances (x y : Phase n) :
    slowSize (shortest (x - y)) = distances x y := by
  funext a
  rw [slowSize, EuclideanSpace.norm_eq, distances]
  congr 1
  refine Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) ?_
  rw [dist_eq_norm]
  exact (shortest_coord _).choose_spec.2

theorem norm_slowSize (x : Lift n) : ‖slowSize x‖ = ‖x‖ := by
  rw [← dist_zero_right (slowSize x), ← dist_zero_right x, dist_pi_def, dist_pi_def]
  simp [slowSize]

theorem norm_lengths (z : Fast n) : ‖lengths z‖ = ‖z‖ := by
  rw [← dist_zero_right (lengths z), ← dist_zero_right z, dist_pi_def, dist_pi_def]
  simp [lengths]

theorem compact_cover (n : Dims p m) :
    ∃ K : Set (Lift n), IsCompact K ∧ ∀ x : Phase n, ∃ z ∈ K, wrap z = x := by
  obtain ⟨R,hR⟩ := (compact_phase n).exists_bound_of_continuousOn
    (continuous_distances 0).continuousOn
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, fun x =>
    ⟨shortest x, ?_, wrap_shortest _⟩⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← norm_slowSize]
  simpa only [← shortest_distances, sub_zero] using hR x (mem_univ _) 

theorem lift_pair (x y : Phase n) : ∃ u v : Lift n,
    wrap u = x ∧ wrap v = y ∧ slowSize (u - v) = distances x y :=
  ⟨shortest (x - y) + shortest y, shortest y,
   by simp, wrap_shortest _, by rw [add_sub_cancel_right, shortest_distances]⟩

theorem lifted_shift (f : Field n) {d : Lift n} (hd : wrap d = 0) (u : State n) :
    lifted f (u + (d, 0)) = lifted f u := by simp [lifted, hd]

theorem velocity_shift (ε : ℝ) (f : Field n) {d : Lift n} (hd : wrap d = 0) (u : State n) :
    velocity ε f (u + (d, 0)) = velocity ε f u := by
  simp only [velocity, lifted_shift f hd]

end DirectedFastSlow

end
