module

public import Network.Data
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! The directed convention is column to row. Induction uses the strict order
on different components, represented by any of their vertices. -/

variable {p m : ℕ}

def signV : Vertex p m → ℝ := Sum.elim (fun _ => -1) (fun _ => 1)

@[simp] theorem signV_slow (a : Fin p) : signV (m := m) (.inl a) = -1 := rfl
@[simp] theorem signV_fast (i : Fin m) : signV (p := p) (.inr i) = 1 := rfl

namespace Bounds

variable {b : Bounds p m} {v w u : Vertex p m}

theorem Reaches.refl (b : Bounds p m) (v) : b.Reaches v v := Relation.ReflTransGen.refl

theorem Reaches.trans (h : b.Reaches v w) (h' : b.Reaches w u) : b.Reaches v u :=
  Relation.ReflTransGen.trans h h'

theorem edge (h : 0 < b.influence w v) : b.Reaches v w := Relation.ReflTransGen.single h

theorem mem_own (b : Bounds p m) (v) : v ∈ b.scc v := ⟨Reaches.refl b v, Reaches.refl b v⟩

instance scc_nonempty (b : Bounds p m) (v) : Nonempty (b.scc v) := ⟨⟨v,b.mem_own v⟩⟩

theorem mem_scc_iff : w ∈ b.scc v ↔ b.Reaches v w ∧ b.Reaches w v := Iff.rfl

theorem scc_eq (h : w ∈ b.scc v) : b.scc w = b.scc v := by
  ext a
  rw [mem_scc_iff, mem_scc_iff]
  exact ⟨fun h' => ⟨h.1.trans h'.1, h'.2.trans h.2⟩,
    fun h' => ⟨h.2.trans h'.1, h'.2.trans h.1⟩⟩

theorem connected (h : w ∈ b.scc v) (h' : u ∈ b.scc v) : b.Reaches w u := h.2.trans h'.1

theorem between (h : w ∈ b.scc v) (h' : u ∈ b.scc v) {a : Vertex p m}
    (ha : b.Reaches w a) (ha' : b.Reaches a u) : a ∈ b.scc v :=
  ⟨h.1.trans ha, ha'.trans h'.2⟩

def Before (b : Bounds p m) (w v : Vertex p m) : Prop := b.Reaches w v ∧ ¬ b.Reaches v w

instance (b : Bounds p m) : Std.Irrefl b.Before := ⟨fun _ h => h.2 h.1⟩

instance (b : Bounds p m) : IsTrans _ b.Before :=
  ⟨fun _ _ _ h h' => ⟨h.1.trans h'.1, fun h'' => h.2 (h'.1.trans h'')⟩⟩

theorem before_wf (b : Bounds p m) : WellFounded b.Before :=
  Finite.wellFounded_of_trans_of_irrefl _

theorem before_of_edge (hw : w ∉ b.scc v) (hu : u ∈ b.scc v)
    (h : 0 < b.influence u w) : b.Before w v := by
  have h' := (edge h).trans hu.2
  exact ⟨h', fun h'' => hw ⟨h'',h'⟩⟩

theorem reaches_closed {P : Vertex p m → Prop} (hv : P v)
    (hs : ∀ i j, P i → 0 < b.influence j i → P j) (hr : b.Reaches v w) : P w := by
  induction hr with
  | refl => exact hv
  | tail _ h ih => exact hs _ _ ih h

/-- Propagation within the submatrix, in either direction. -/
theorem along_scc {P : b.scc v → Prop} {i j : b.scc v} (hi : P i)
    (hs : ∀ a c : b.scc v, P a → 0 < b.influence c a → P c) : P j := by
  suffices ∀ x, b.Reaches i x → ∀ hx : x ∈ b.scc v, P ⟨x,hx⟩ from
    this j (connected i.property j.property) j.property
  intro x hx
  induction hx with
  | refl => exact fun _ => hi
  | @tail a c ha hac ih =>
    intro hc
    have ha' := between i.property hc ha (edge hac)
    exact hs ⟨a,ha'⟩ ⟨c,hc⟩ (ih ha') hac

theorem against_scc {P : b.scc v → Prop} {i j : b.scc v} (hi : P i)
    (hs : ∀ a c : b.scc v, P a → 0 < b.influence a c → P c) : P j := by
  suffices ∀ x, b.Reaches x i → ∀ hx : x ∈ b.scc v, P ⟨x,hx⟩ from
    this j (connected j.property i.property) j.property
  intro x hx
  induction hx using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ => hi
  | @head a c hac hc ih =>
    intro ha
    have hc' := between ha i.property (edge hac) hc
    exact hs ⟨c,hc'⟩ ⟨a,ha⟩ (ih hc') hac

def damping (b : Bounds p m) : Vertex p m → ℝ := Sum.elim (fun _ => 0) b.loss.γ

@[simp] theorem damping_slow (b : Bounds p m) (a) : b.damping (.inl a) = 0 := rfl
@[simp] theorem damping_fast (b : Bounds p m) (i) : b.damping (.inr i) = b.loss.γ i := rfl

def pencil (b : Bounds p m) (y : ℝ) : Matrix (Vertex p m) (Vertex p m) ℝ :=
  b.influence + Matrix.diagonal (fun j => signV j * y - b.damping j)

theorem pencil_eq (b : Bounds p m) (y : ℝ) :
    b.pencil y = Matrix.fromBlocks (b.A - y • 1) b.U b.V (-b.loss.D + y • 1) := by
  ext (a|i) (c|j)
  · by_cases h : a = c <;> simp [pencil, influence, h, sub_eq_add_neg]
  · simp [pencil, influence]
  · simp [pencil, influence]
  · by_cases h : i = j <;>
      simp [pencil, influence, Loss.D, h]
    ring

theorem W_pencil (b : Bounds p m) (v) (y : ℝ) :
    b.W v y = (b.pencil y).submatrix Subtype.val Subtype.val := by
  rw [pencil_eq]
  rfl

theorem W_diag (b : Bounds p m) (v) (y : ℝ) (i : b.scc v) :
    b.W v y i i = b.influence i i + (signV i.val * y - b.damping i) := by
  simp [W_pencil, pencil]

theorem W_off (b : Bounds p m) (v) (y : ℝ) {i j : b.scc v} (h : i ≠ j) :
    b.W v y i j = b.influence i j := by
  simp [W_pencil, pencil, diagonal_apply_ne _ (show i.val ≠ j.val from fun e => h (Subtype.ext e))]

theorem Valid.W_metzler (hb : b.Valid) (v) (y : ℝ) : Metzler (b.W v y) := by
  intro i j hij
  rw [b.W_off _ _ hij]
  exact hb.nonneg _ _

theorem Valid.W_pos (hb : b.Valid) {y : ℝ} {x : b.scc v → ℝ}
    (hx : 0 ≤ x) (hx' : x ≠ 0) {r : ℝ} (he : b.W v y *ᵥ x ≤ r • x) :
    ∀ j, 0 < x j := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx'
  have hi' : 0 < x i := lt_of_le_of_ne (hx i) hi.symm
  obtain ⟨c,hc⟩ := (hb.W_metzler v y).shift
  intro j
  apply along_scc (P := fun a => 0 < x a) hi'
  intro a d ha had
  by_cases h : d = a
  · rwa [h]
  have hp : 0 < ((c • 1 + b.W v y) *ᵥ x) d :=
    Finset.sum_pos' (fun k _ => mul_nonneg (hc d k) (hx k))
      ⟨a, Finset.mem_univ _, mul_pos (by simp [h, W_off _ _ _ h, had]) ha⟩
  rw [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp
  refine lt_of_le_of_ne (hx d) fun hd => ?_
  have he' : (b.W v y *ᵥ x) d ≤ r * x d := he d
  change 0 = x d at hd
  rw [← hd, mul_zero] at hp he'
  exact (by simpa using hp : 0 < (b.W v y *ᵥ x) d).not_ge he'

theorem Valid.W_left_pos (hb : b.Valid) {y : ℝ} {x : b.scc v → ℝ}
    (hx : 0 ≤ x) (hx' : x ≠ 0) {r : ℝ} (he : x ᵥ* b.W v y ≤ r • x) :
    ∀ j, 0 < x j := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx'
  have hi' : 0 < x i := lt_of_le_of_ne (hx i) hi.symm
  obtain ⟨c,hc⟩ := (hb.W_metzler v y).transpose.shift
  intro j
  apply against_scc (P := fun a => 0 < x a) hi'
  intro a d ha had
  by_cases h : d = a
  · rwa [h]
  have hp : 0 < ((c • 1 + (b.W v y)ᵀ) *ᵥ x) d :=
    Finset.sum_pos' (fun k _ => mul_nonneg (hc d k) (hx k))
      ⟨a, Finset.mem_univ _, mul_pos (by
        simp [h, W_off _ _ _ (Ne.symm h), had]) ha⟩
  rw [add_mulVec, smul_mulVec, one_mulVec, mulVec_transpose, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at hp
  refine lt_of_le_of_ne (hx d) fun hd => ?_
  have he' : (x ᵥ* b.W v y) d ≤ r * x d := he d
  change 0 = x d at hd
  rw [← hd, mul_zero] at hp he'
  exact (by simpa using hp : 0 < (x ᵥ* b.W v y) d).not_ge he'

theorem Valid.W_eigen (hb : b.Valid) (v) (y : ℝ) :
    ∃ w : b.scc v → ℝ, (∀ j, 0 < w j) ∧ b.W v y *ᵥ w = sa (b.W v y) • w := by
  obtain ⟨w, hw, hne, he⟩ := (hb.W_metzler v y).pf.1
  exact ⟨w, hb.W_pos hw hne he.le, he⟩

theorem Valid.W_left_eigen (hb : b.Valid) (v) (y : ℝ) :
    ∃ w : b.scc v → ℝ, (∀ j, 0 < w j) ∧ w ᵥ* b.W v y = sa (b.W v y) • w := by
  obtain ⟨w, hw, hne, he⟩ := (hb.W_metzler v y).left_pf
  exact ⟨w, hb.W_left_pos hw hne he.le, he⟩

end Bounds

end DirectedFastSlow

end
