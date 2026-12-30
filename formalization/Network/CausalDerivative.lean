module

public import Network.VarGrowth

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! The differential of the original lifted field respects every closed
set of predecessors. The extension agrees there as a germ, even at product
faces. -/

variable {p m : ℕ} {n : Dims p m} {b : Bounds p m}
  {Z : Set (Fast n)} {f : Field n} {y : State n}

theorem derivative_F (h : DifferentiableAt ℝ (lifted f) y) (V : State n) (a) :
    (fderiv ℝ (lifted f) y V).1 a = fderiv ℝ (fun u => (lifted f u).1 a) y V := by
  rw [fderiv_apply h.fst, h.hasFDerivAt.fst.fderiv]
  rfl

theorem derivative_G (h : DifferentiableAt ℝ (lifted f) y) (V : State n) (i) :
    (fderiv ℝ (lifted f) y V).2 i = fderiv ℝ (fun u => (lifted f u).2 i) y V := by
  rw [fderiv_apply h.snd, h.hasFDerivAt.snd.fderiv]
  rfl

theorem Extension.deriv_eq (e : Extension 1 f Z) (hy : y ∈ tube Z) :
    fderiv ℝ (lifted e.g) y = fderiv ℝ (lifted f) y := by
  have he : velocity 1 f = lifted f := by ext <;> simp [velocity]
  rw [(e.near y hy).fderiv_eq,he]

namespace Bounds

def mask (b : Bounds p m) (v : Vertex p m) (n : Dims p m) : State n →L[ℝ] State n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u =>
        (fun a => if b.Reaches (.inl a) v then u.1 a else 0,
         fun i => if b.Reaches (.inr i) v then u.2 i else 0)
      map_add' := by
        intro u w
        apply Prod.ext <;> funext j <;> simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply] <;>
          split <;> simp
      map_smul' := by
        intro c u
        apply Prod.ext <;> funext j <;> simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply] <;>
          split <;> simp }

theorem mask_slow (b : Bounds p m) (v) (u : State n) (a) :
    (b.mask v n u).1 a = if b.Reaches (.inl a) v then u.1 a else 0 := rfl
theorem mask_fast (b : Bounds p m) (v) (u : State n) (i) :
    (b.mask v n u).2 i = if b.Reaches (.inr i) v then u.2 i else 0 := rfl

theorem mask_zero (b : Bounds p m) (v) (u : State n) :
    b.mask v n u = 0 ↔ ∀ j, b.Reaches j v → sizes u j = 0 := by
  constructor
  · intro h
    rintro (a|i) hj
    · have h' := congrArg (fun y => y.1 a) h
      simp only [mask_slow,ite_eq_left hj,Prod.fst_zero,Pi.zero_apply] at h'
      exact norm_eq_zero.mpr h'
    · have h' := congrArg (fun y => y.2 i) h
      simp only [mask_fast,ite_eq_left hj,Prod.snd_zero,Pi.zero_apply] at h'
      exact norm_eq_zero.mpr h'
  · intro h
    apply Prod.ext
    · funext a
      rw [mask_slow]
      split
      · exact norm_eq_zero.mp (h (.inl a) ‹_›)
      · rfl
    · funext i
      rw [mask_fast]
      split
      · exact norm_eq_zero.mp (h (.inr i) ‹_›)
      · rfl

theorem block_mask {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {v i j : Vertex p m}
    {L : E →L[ℝ] F} (h : b.Reaches i v) (hl : i ≠ j → ‖L‖ ≤ b.influence i j)
    (x : E) : L x = L (if b.Reaches j v then x else 0) := by
  split
  · rfl
  rename_i hn
  have hne : i ≠ j := fun he => hn (he ▸ h)
  have hz : L = 0 := norm_le_zero_iff.mp ((hl hne).trans
    (le_of_not_gt fun hp => hn ((edge hp).trans h)))
  simp [hz]

theorem mask_deriv (hf : b.OnProduct Z f) (hy : y ∈ tube Z) (v) (u : State n) :
    b.mask v n (fderiv ℝ (lifted f) y u) =
      b.mask v n (fderiv ℝ (lifted f) y (b.mask v n u)) := by
  have hd := hf.1.diff hy
  obtain ⟨_,hB,hV,_,hA,hU⟩ := hf.2.2 y hy
  apply Prod.ext
  · funext a
    rw [mask_slow,mask_slow]
    split
    · rename_i ha
      rw [derivative_F hd,derivative_F hd,block_F hd,block_F hd]
      congr 1
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [mask_slow]
        exact block_mask (j := .inl c) ha (fun h => hA a c (fun e => h (by rw [e]))) _
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [mask_fast]
        exact block_mask (j := .inr i) ha (fun _ => hU a i) _
    · rfl
  · funext i
    rw [mask_fast,mask_fast]
    split
    · rename_i hi
      rw [derivative_G hd,derivative_G hd,block_G hd,block_G hd]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [mask_slow]
        exact block_mask (j := .inl a) hi (fun _ => hV i a) _
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [mask_fast]
        exact block_mask (j := .inr j) hi (fun h => hB i j (fun e => h (by rw [e]))) _
    · rfl

end Bounds

end DirectedFastSlow

end
