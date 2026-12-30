module

public import Network.Decay
public import Network.Graph

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Scalar integrating factors used in the converse arguments. -/

variable {I : Set ℝ} {g g' : ℝ → ℝ} {a z : ℝ}

theorem mono_of_deriv (hI : Convex ℝ I) (hd : ∀ t ∈ I, HasDerivAt g (g' t) t)
    (h : ∀ t ∈ I, 0 ≤ g' t) : MonotoneOn g I := by
  exact monotoneOn_of_hasDerivWithinAt_nonneg hI
    (fun _ ht => (hd _ ht).continuousAt.continuousWithinAt)
    (fun _ ht => (hd _ (interior_subset ht)).hasDerivWithinAt)
    (fun _ ht => h _ (interior_subset ht))

theorem anti_of_deriv (hI : Convex ℝ I) (hd : ∀ t ∈ I, HasDerivAt g (g' t) t)
    (h : ∀ t ∈ I, g' t ≤ 0) : AntitoneOn g I := by
  have hm := mono_of_deriv hI (g := fun s => -g s) (g' := fun s => -g' s)
    (fun _ ht => (hd _ ht).neg) (fun _ ht => neg_nonneg.mpr (h _ ht))
  exact fun _ hx _ hy hxy => neg_le_neg_iff.mp (hm hx hy hxy)

theorem deriv_factor {t : ℝ} (hd : HasDerivAt g (g' t) t) (a : ℝ) :
    HasDerivAt (fun r => Real.exp (a*r) * g r) (Real.exp (a*t) * (g' t + a * g t)) t := by
  convert (((hasDerivAt_id' t).const_mul a).exp.mul hd) using 1
  ring

theorem factor_mono (hI : Convex ℝ I) (hd : ∀ t ∈ I, HasDerivAt g (g' t) t)
    (h : ∀ t ∈ I, 0 ≤ g' t + a * g t) :
    MonotoneOn (fun t => Real.exp (a*t) * g t) I :=
  mono_of_deriv hI (fun t ht => deriv_factor (hd t ht) a)
    (fun _ ht => mul_nonneg (Real.exp_pos _).le (h _ ht))

theorem factor_anti (hI : Convex ℝ I) (hd : ∀ t ∈ I, HasDerivAt g (g' t) t)
    (h : ∀ t ∈ I, g' t + a * g t ≤ 0) :
    AntitoneOn (fun t => Real.exp (a*t) * g t) I :=
  anti_of_deriv hI (fun t ht => deriv_factor (hd t ht) a)
    (fun _ ht => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (h _ ht))

theorem nonpos_of_bounded_factor (hm : MonotoneOn (fun t => Real.exp (a*t) * g t) (Ici 0))
    (haz : a < z) {C : ℝ} (hC : ∀ t ≥ 0, Real.exp (z*t) * g t ≤ C) :
    ∀ t ≥ 0, g t ≤ 0 := by
  intro t ht
  have hle : Real.exp (a*t) * g t ≤ 0 := by
    refine ge_of_tendsto (exp_decay C (sub_pos.mpr haz)) ?_
    filter_upwards [eventually_ge_atTop t] with s hs
    have hs' := ht.trans hs
    apply (hm ht hs' hs).trans
    have h := mul_le_mul_of_nonneg_right (hC s hs') (Real.exp_pos (-(z-a)*s)).le
    rw [mul_right_comm, ← Real.exp_add, show z*s + -(z-a)*s = a*s by ring] at h
    exact h
  exact nonpos_of_mul_nonpos_right hle (Real.exp_pos _)

end DirectedFastSlow

end
