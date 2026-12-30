module

public import Network.GraphTransport

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! The graph is continuously Fréchet differentiable on its whole
Euclidean lift. In particular this proof imposes no simplicity or
transversality assumption on the admissible intervals. -/

variable {p m : ℕ} {n : Dims p m} {b : Bounds p m}
  {Z : Set (Fast n)} {f : Field n} {ψ : Graph n}

namespace Extension

variable (e : Extension 1 f Z)

theorem graph_secant (hZ : Convex ℝ Z) (hb : b.Valid)
    (hf : b.OnProduct Z f) (hi : InProduct 1 f Z ψ)
    (hs : LiftSlope b.least ψ) (x : Lift n) :
    SecantClosed (fun a => ψ (wrap a)) x
      (fun v w => b.Controlled (e.back (graphPoint ψ x) (v,w))) := by
  intro A B c v w hA hB hv hw j r hr
  obtain ⟨C,hC⟩ := hr
  refine ⟨C*‖v‖,fun t ht => ?_⟩
  have hg := hi.1.continuous_point
  have huv : Tendsto (fun i => c i • (graphPoint ψ (A i) - graphPoint ψ (B i))) atTop
      (𝓝 (v,w)) := hv.prodMk_nhds hw
  have hl := secant_limit (e.flow_strict (graphPoint ψ x) (-t))
    ((hg.tendsto x).comp hA) ((hg.tendsto x).comp hB) huv
  have he := ((continuous_apply j).comp cont_sizes).tendsto _ |>.comp hl
  rw [mul_right_comm C]
  apply le_of_tendsto_of_tendsto he (hv.norm.const_mul (C * Real.exp (r*t)))
  filter_upwards with i
  change sizes (c i • (e.flow (graphPoint ψ (A i)) (-t) -
    e.flow (graphPoint ψ (B i)) (-t))) j ≤ _
  rw [sizes_smul,Pi.smul_apply,smul_eq_mul,norm_smul,Real.norm_eq_abs,mul_left_comm (C * _)]
  exact mul_le_mul_of_nonneg_left
    (e.history_growth hZ hb hf hi hs hC _ _ t ht) (abs_nonneg _)

include e in
theorem graph_strict [NeZero m] (hZ : Convex ℝ Z) (hb : b.Valid)
    (ht : b.IterBounded) (hf : b.OnProduct Z f) (hi : InProduct 1 f Z ψ)
    (hs : LiftSlope b.least ψ) (x : Lift n) :
    ∃ L, HasStrictFDerivAt (𝕜 := ℝ) (fun a => ψ (wrap a)) L x := by
  refine (e.graph_secant hZ hb hf hi hs x).linear hs.bound ?_ ?_ ?_
  · intro v w v' w' h g
    have h' := h.add g
    have he : e.back (graphPoint ψ x) (v+v',w+w') =
        fun t => e.back (graphPoint ψ x) (v,w) t + e.back (graphPoint ψ x) (v',w') t := by
      funext t
      exact map_add (e.tangent _ (-t)) (v,w) (v',w')
    rw [he]
    exact h'
  · intro c v w h
    have he : e.back (graphPoint ψ x) (c • v,c • w) =
        fun t => c • e.back (graphPoint ψ x) (v,w) t := by
      funext t
      exact map_smul (e.tangent _ (-t)) c (v,w)
    rw [he]
    exact h.smul c
  · intro v w w' h g
    let u : State n := (v,w) - (v,w')
    have he : e.back (graphPoint ψ x) u =
        fun t => e.back (graphPoint ψ x) (v,w) t - e.back (graphPoint ψ x) (v,w') t := by
      funext t
      exact map_sub (e.tangent _ (-t)) (v,w) (v,w')
    have hg : b.Controlled (e.back (graphPoint ψ x) u) := by rw [he]; exact h.sub g
    have h₀ := Bounds.var_unique (x := fun t => e.flow (graphPoint ψ x) (-t)) e hb ht hf
      (fun t _ => e.graph_mem hi x (-t))
      (fun t _ => e.back_deriv (graphPoint ψ x) u t) hg (by simp [u])
    rw [e.back_zero] at h₀
    exact sub_eq_zero.mp (congrArg Prod.snd h₀)

end Extension

theorem InProduct.graph_C1 [NeZero m] {z : Fast n} {r : Fin m → ℝ} (hb : b.Valid)
    (ht : b.IterBounded) (hf : b.OnProduct (balls z r) f)
    (hi : InProduct 1 f (balls z r) ψ) (hs : LiftSlope b.least ψ) :
    GraphC1 ψ := by
  obtain ⟨e⟩ := exists_extension 1 hf.1 (compact_balls _ _)
  exact C1_of_strict (e.graph_strict (convex_balls z r) hb ht hf hi hs)

end DirectedFastSlow

end
