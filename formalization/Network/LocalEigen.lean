module

public import Network.PositivePaths

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Perron vectors on the slow and fast principal restrictions. -/

namespace Bounds

variable {ι κ : Type} {p m : ℕ} {b : Bounds p m} {v : Vertex p m}
  {r : ι → Vertex p m} {s : κ → Vertex p m} {M : Matrix ι κ ℝ}

def OnComp (b : Bounds p m) (v : Vertex p m) (r : ι → Vertex p m) (x : ι → ℝ) : Prop :=
  ∀ ⦃i⦄, x i ≠ 0 → r i ∈ b.scc v

theorem OnComp.down {x : ι → ℝ} (hx : b.OnComp v r x) : b.Down v r x :=
  fun _ h => (hx h).1

theorem OnComp.up {x : ι → ℝ} (hx : b.OnComp v r x) : b.Up v r x :=
  fun _ h => (hx h).2

theorem OnComp.smul {x : ι → ℝ} (hx : b.OnComp v r x) (a : ℝ) : b.OnComp v r (a • x) :=
  fun _ h => hx (fun he => h (by simp [he]))

theorem Follows.right_eq [Fintype κ] (h : b.Follows r s M)
    {x y : κ → ℝ} (hx : b.Down v s x) (hy : b.Down v s y)
    (he : ∀ j, s j ∈ b.scc v → x j = y j) {i} (hi : r i ∈ b.scc v) :
    (M *ᵥ x) i = (M *ᵥ y) i := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases ha : M i j = 0
  · simp [ha]
  by_cases hj : s j ∈ b.scc v
  · rw [he _ hj]
  have hn : ¬ b.Reaches v (s j) := fun hj' => hj ⟨hj',(h ha).trans hi.2⟩
  rw [show x j = 0 from not_ne_iff.mp (fun hz => hn (hx hz)),
    show y j = 0 from not_ne_iff.mp (fun hz => hn (hy hz))]

theorem Follows.left_eq [Fintype ι] (h : b.Follows r s M)
    {x y : ι → ℝ} (hx : b.Up v r x) (hy : b.Up v r y)
    (he : ∀ i, r i ∈ b.scc v → x i = y i) {j} (hj : s j ∈ b.scc v) :
    (x ᵥ* M) j = (y ᵥ* M) j := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases ha : M i j = 0
  · simp [ha]
  by_cases hi : r i ∈ b.scc v
  · rw [he _ hi]
  have hn : ¬ b.Reaches (r i) v := fun hi' => hi ⟨hj.1.trans (h ha),hi'⟩
  rw [show x i = 0 from not_ne_iff.mp (fun hz => hn (hx hz)),
    show y i = 0 from not_ne_iff.mp (fun hz => hn (hy hz))]

theorem extend_nn_ne [Fintype ι] {s : Set ι} {x : s → ℝ} (hx : 0 ≤ x) (hn : x ≠ 0) :
    0 ≤ extendZero x ∧ extendZero x ≠ 0 := by
  constructor
  · intro j
    by_cases hj : j ∈ s
    · rw [extendZero_mem x hj]
      exact hx _
    · rw [extendZero_out x hj]; exact le_rfl
  · intro he
    apply hn
    funext j
    have h := congrFun he j
    rw [extendZero_mem x j.property] at h
    exact h

variable {S : Matrix (Fin m) (Fin p) ℝ}

theorem Valid.slow_pf (hb : b.Valid) (hs : Nonneg S) (hv : b.HasSlow v) :
    ∃ y : ℝ, ∃ x, 0 ≤ x ∧ x ≠ 0 ∧ b.OnComp v Sum.inl x ∧ b.cutT v S x = y • x := by
  let s := {a : Fin p | Sum.inl a ∈ b.scc v}
  have : Nonempty s := Set.nonempty_coe_sort.mpr hv
  let M := (b.T S).submatrix (fun i : s => i.val) (fun i : s => i.val)
  have hm : Nonneg M := fun i j => hb.T_nn hs i j
  obtain ⟨x,hx,hn,he⟩ := hm.metzler.pf.1
  obtain ⟨hz,hz'⟩ := extend_nn_ne hx hn
  refine ⟨sa M,extendZero x,hz,hz',?_,?_⟩
  · exact fun i hi => by_contra fun hi' => hi (extendZero_out x hi')
  funext a
  by_cases ha : Sum.inl a ∈ b.scc v
  · rw [cutT,ite_eq_left ha,Pi.smul_apply,extendZero_mem x ha]
    exact (extendZero_mulVec (M := b.T S) x ⟨a,ha⟩).trans (congrFun he ⟨a,ha⟩)
  · rw [cutT,ite_eq_right ha,Pi.smul_apply,extendZero_out x ha,smul_zero]

theorem Valid.fast_pf (hb : b.Valid) (hs : Nonneg S) (hv : b.HasFast v) :
    ∃ r z, 0 ≤ z ∧ z ≠ 0 ∧ b.OnComp v Sum.inr z ∧ b.cutQ v S z = (b.cap-r) • z := by
  let s := {i : Fin m | Sum.inr i ∈ b.scc v}
  have : Nonempty s := Set.nonempty_coe_sort.mpr hv
  let M := (b.Q S).submatrix (fun i : s => i.val) (fun i : s => i.val)
  have hm : Nonneg M := fun i j => hb.Q_nn hs i j
  obtain ⟨z,hz,hn,he⟩ := hm.metzler.left_pf
  obtain ⟨hx,hx'⟩ := extend_nn_ne hz hn
  refine ⟨b.cap - sa M,extendZero z,hx,hx',?_,?_⟩
  · exact fun i hi => by_contra fun hi' => hi (extendZero_out z hi')
  rw [sub_sub_cancel]
  funext i
  by_cases hi : Sum.inr i ∈ b.scc v
  · rw [cutQ,ite_eq_left hi,Pi.smul_apply,extendZero_mem z hi]
    exact (extendZero_vecMul (M := b.Q S) z ⟨i,hi⟩).trans (congrFun he ⟨i,hi⟩)
  · rw [cutQ,ite_eq_right hi,Pi.smul_apply,extendZero_out z hi,smul_zero]

end Bounds

end DirectedFastSlow

end
