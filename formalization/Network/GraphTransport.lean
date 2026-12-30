module

public import Network.Secants
public import Network.Sheet

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Apply the growth bounds to genuine pairs of complete graph histories.
The constants do not depend on the base point, direction or secant size. -/

open Bounds

variable {p m : ℕ} {n : Dims p m} {b : Bounds p m}
  {Z : Set (Fast n)} {f : Field n} {ψ : Graph n} {ε : ℝ} {r C : ℝ}

def graphPoint (ψ : Graph n) (x : Lift n) : State n := (x,ψ (wrap x))

theorem Invariant.continuous_point (hi : Invariant ε f ψ) : Continuous (graphPoint ψ) :=
  continuous_id.prodMk (hi.1.comp continuous_wrap)

namespace Extension

variable (e : Extension ε f Z)

theorem along_graph (hi : InProduct ε f Z ψ) (x : Lift n) (t : ℝ) :
    (e.flow (graphPoint ψ x) t).2 = ψ (wrap (e.flow (graphPoint ψ x) t).1) :=
  (e.graph_flow hi.1 hi.2 x).stays t

theorem graph_mem (hi : InProduct ε f Z ψ) (x : Lift n) (t : ℝ) :
    e.flow (graphPoint ψ x) t ∈ tube Z := by
  change (e.flow (graphPoint ψ x) t).2 ∈ Z
  rw [e.along_graph hi]
  exact hi.2 _

def back (u v : State n) (t : ℝ) := e.tangent u (-t) v

@[simp] theorem back_zero (u v : State n) : e.back u v 0 = v := by simp [back]

theorem back_deriv (u v : State n) (t : ℝ) :
    HasDerivAt (e.back u v) (-(fderiv ℝ (lifted e.g) (e.flow u (-t)) (e.back u v t))) t := by
  have h := (e.tangent_deriv u v (-t)).scomp t (hasDerivAt_id' t).neg
  simp only [Function.comp_def,neg_smul,one_smul] at h
  exact h

variable (e : Extension 1 f Z)

theorem history_growth (hZ : Convex ℝ Z) (hb : b.Valid)
    (hf : b.OnProduct Z f) (hi : InProduct 1 f Z ψ) (hs : LiftSlope b.least ψ)
    {j} (h : b.Envelope j r C) (x y : Lift n) (t : ℝ) (hτ : 0 ≤ t) :
    sizes (e.flow (graphPoint ψ x) (-t) - e.flow (graphPoint ψ y) (-t)) j ≤
      C * Real.exp (r*t) * ‖x-y‖ := by
  by_cases hxy : x = y
  · subst y
    cases j <;> simp [sizes,slowSize,lengths]
  let U := fun x t => e.flow (graphPoint ψ x) (-t)
  let V := fun t => U x t - U y t
  let dV := fun t => -(velocity 1 f (U x t) - velocity 1 f (U y t))
  have hder (x) (s : ℝ) : HasDerivAt (U x) (-velocity 1 f (U x s)) s := by
    have hg := (e.graph_flow hi.1 hi.2 x).solves.hasDerivAt (-s)
    simpa only [U,graphPoint,Function.comp_def,neg_smul,one_smul] using hg.scomp s (hasDerivAt_id' s).neg
  have hd (s) : HasDerivAt V (dV s) s := by
    simpa only [V,dV,neg_sub_neg,neg_sub] using (hder x s).fun_sub (hder y s)
  have he (s) : lengths (V s).2 ≤ b.least *ᵥ slowSize (V s).1 := by
    have hg (a) : (U a s).2 = ψ (wrap (U a s).1) := e.along_graph hi a _
    change lengths ((U x s).2 - (U y s).2) ≤ b.least *ᵥ slowSize ((U x s).1 - (U y s).1)
    rw [hg,hg]
    exact hs _ _
  let u : b.SlowCurve :=
    { D := ‖x-y‖
      pos := norm_sub_pos_iff.mpr hxy
      X := fun s => slowSize (V s).1
      dSq := fun s a => 2 * pairings (V s) (dV s) (.inl a)
      nonneg := fun _ _ _ => norm_nonneg _
      initial := fun a => by simpa [V,U,graphPoint,slowSize] using norm_le_pi_norm (x-y) a
      deriv := fun s _ a => sizes_deriv (hd s) (.inl a)
      upper := by
        intro s _ a
        have h1 := diff_pairing hZ hb hf (e.graph_mem hi x (-s)) (e.graph_mem hi y (-s))
          (.inl a)
        rw [influence,fromBlocks_mulVec,damping_slow,zero_mul,zero_sub,signV_slow,neg_one_mul,
          mul_neg,neg_le_neg_iff] at h1
        change pairings (V s) (dV s) (.inl a) ≤ ‖(V s).1 a‖ *
          ((b.A *ᵥ slowSize (V s).1) a + (b.U *ᵥ lengths (V s).2) a) at h1
        have hl := mulVec_mono hb.2.2.2.1 (he s) a
        rw [Bounds.T,add_mulVec,← mulVec_mulVec,Pi.add_apply,mul_assoc]
        exact mul_le_mul_of_nonneg_left (h1.trans
          (mul_le_mul_of_nonneg_left (add_le_add_right hl _) (norm_nonneg _))) two_pos.le }
  refine le_trans ?_ (h.2 u t hτ)
  cases j with
  | inl a => exact le_rfl
  | inr i => exact he t i

end Extension

end DirectedFastSlow

end
