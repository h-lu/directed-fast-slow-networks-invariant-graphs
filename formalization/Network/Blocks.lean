module

public import Network.Data
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Calculus on the lifted product with its original Euclidean blocks. -/

variable {p m : ℕ} {n : Dims p m} {f : Field n} {Z : Set (Fast n)}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem C1Near.diff (h : C1Near Z f) {y : State n} (hy : y ∈ tube Z) :
    DifferentiableAt ℝ (lifted f) y := by
  obtain ⟨O, ho, hz, hc⟩ := h
  exact (hc.differentiableOn one_ne_zero y (hz hy)).differentiableAt (ho.mem_nhds (hz hy))

theorem C1Near.diffF (h : C1Near Z f) {y : State n} (hy : y ∈ tube Z) (a) :
    DifferentiableAt ℝ (fun u => (lifted f u).1 a) y :=
  differentiableAt_pi.mp (h.diff hy).fst a

theorem C1Near.diffG (h : C1Near Z f) {y : State n} (hy : y ∈ tube Z) (i) :
    DifferentiableAt ℝ (fun u => (lifted f u).2 i) y :=
  differentiableAt_pi.mp (h.diff hy).snd i

theorem singleCLM_apply {ι : Type} [DecidableEq ι] {V : ι → Type}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] (i : ι) (v : V i) :
    (ContinuousLinearMap.pi (Pi.single (M := fun j => V i →L[ℝ] V j)
      i (ContinuousLinearMap.id ℝ (V i)))) v = Pi.single i v := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne h]

theorem partial_slow {y : State n} {g : State n → F} (h : DifferentiableAt ℝ g y)
    (a) (v : E (n.k a)) :
    fderiv ℝ (fun x => g (Function.update y.1 a x, y.2)) (y.1 a) v =
      fderiv ℝ g y (Pi.single a v, 0) := by
  have h₁ := (hasFDerivAt_update (𝕜 := ℝ) y.1 (i := a) (y.1 a)).prodMk
    (hasFDerivAt_const y.2 (y.1 a))
  have h₂ : HasFDerivAt g (fderiv ℝ g y) ((fun x => (Function.update y.1 a x, y.2)) (y.1 a)) := by
    simpa only [Function.update_eq_self] using h.hasFDerivAt
  have he := DFunLike.congr_fun (HasFDerivAt.comp _ (f := (fun x => (Function.update y.1 a x, y.2))) h₂ h₁).fderiv v
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, zero_apply, singleCLM_apply] using he

theorem partial_fast {y : State n} {g : State n → F} (h : DifferentiableAt ℝ g y)
    (i) (v : E (n.q i)) :
    fderiv ℝ (fun z => g (y.1, Function.update y.2 i z)) (y.2 i) v =
      fderiv ℝ g y (0, Pi.single i v) := by
  have h₁ := (hasFDerivAt_const (𝕜 := ℝ) y.1 (y.2 i)).prodMk
    (hasFDerivAt_update (𝕜 := ℝ) y.2 (i := i) (y.2 i))
  have h₂ : HasFDerivAt g (fderiv ℝ g y) ((fun z => (y.1, Function.update y.2 i z)) (y.2 i)) := by
    simpa only [Function.update_eq_self] using h.hasFDerivAt
  have he := DFunLike.congr_fun (HasFDerivAt.comp _ (f := (fun z => (y.1, Function.update y.2 i z))) h₂ h₁).fderiv v
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, zero_apply, singleCLM_apply] using he

theorem block_expansion {y : State n} {g : State n → F} (h : DifferentiableAt ℝ g y)
    (v : State n) :
    fderiv ℝ g y v =
      (∑ a, fderiv ℝ (fun x => g (Function.update y.1 a x, y.2)) (y.1 a) (v.1 a)) +
      (∑ i, fderiv ℝ (fun z => g (y.1, Function.update y.2 i z)) (y.2 i) (v.2 i)) := by
  simp_rw [partial_slow h, partial_fast h]
  rw [← map_sum, ← map_sum, ← map_add]
  congr 1
  apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.univ_sum_single]

theorem block_F {y : State n} (h : DifferentiableAt ℝ (lifted f) y)
    (v : State n) (a) :
    fderiv ℝ (fun u => (lifted f u).1 a) y v =
      (∑ c, Fx f y a c (v.1 c)) + (∑ i, Fz f y a i (v.2 i)) := by
  exact block_expansion (g := fun u => (lifted f u).1 a)
    (differentiableAt_pi.mp h.fst a) v

theorem block_G {y : State n} (h : DifferentiableAt ℝ (lifted f) y)
    (v : State n) (i) :
    fderiv ℝ (fun u => (lifted f u).2 i) y v =
      (∑ a, Gx f y i a (v.1 a)) + (∑ j, Gz f y i j (v.2 j)) := by
  exact block_expansion (g := fun u => (lifted f u).2 i)
    (differentiableAt_pi.mp h.snd i) v

theorem inner_mvt {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : Set F} (hD : Convex ℝ D) {x y : F} (hx : x ∈ D) (hy : y ∈ D)
    (g : F → V) (hg : ∀ u ∈ D, DifferentiableAt ℝ g u) (v : V) :
    ∃ u ∈ D, ⟪v, g x - g y⟫_ℝ = ⟪v, fderiv ℝ g u (x - y)⟫_ℝ := by
  let l := AffineMap.lineMap (k := ℝ) y x
  have hl (t : ℝ) : HasDerivAt (fun s => l s) (x - y) t := by
    simpa [l, AffineMap.lineMap_apply_module'] using
      (((hasDerivAt_id' t).smul_const (x - y)).add_const y)
  have hd (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => ⟪v, g (l s)⟫_ℝ) ⟪v, fderiv ℝ g (l t) (x - y)⟫_ℝ t := by
    have ht' := (hg (l t) (hD.lineMap_mem hy hx ht)).hasFDerivAt.comp_hasDerivAt t (hl t)
    simpa only [inner_zero_left, zero_add, add_zero, Function.comp_def] using
      (hasDerivAt_const t v).inner ℝ ht'
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (fun s => ⟪v, g (l s)⟫_ℝ)
    (fun s => ⟪v, fderiv ℝ g (l s) (x - y)⟫_ℝ) zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  exact ⟨l t, hD.lineMap_mem hy hx (Ioo_subset_Icc_self ht), by
    simpa [l, inner_sub_right] using he.symm⟩

end DirectedFastSlow

end
