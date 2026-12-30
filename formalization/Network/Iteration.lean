module

public import Network.ComponentWeights
public import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Monotone Riccati iteration. A common shift on fast rows lets us work with
nonnegative matrices throughout. Its fixed point equation is exactly (1.12). -/

variable {ι κ ν : Type}

theorem Nonneg.add {A B : Matrix ι κ ℝ} (h : Nonneg A) (g : Nonneg B) :
    Nonneg (A + B) := fun i j => add_nonneg (h i j) (g i j)

theorem Nonneg.mul [Fintype κ] {A : Matrix ι κ ℝ} {B : Matrix κ ν ℝ}
    (h : Nonneg A) (g : Nonneg B) : Nonneg (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (h i k) (g k j)

theorem Nonneg.vec [Fintype ι] {A : Matrix ι κ ℝ} (h : Nonneg A)
    {w : ι → ℝ} (hw : 0 ≤ w) : 0 ≤ w ᵥ* A :=
  fun j => Finset.sum_nonneg fun i _ => mul_nonneg (show 0 ≤ w i from hw i) (h i j)

def EntryLE (A B : Matrix ι κ ℝ) : Prop := ∀ i j, A i j ≤ B i j

theorem EntryLE.rfl (A : Matrix ι κ ℝ) : EntryLE A A := fun _ _ => le_rfl

theorem EntryLE.add {A B C D : Matrix ι κ ℝ} (h : EntryLE A B) (g : EntryLE C D) :
    EntryLE (A+C) (B+D) := fun i j => add_le_add (h i j) (g i j)

theorem EntryLE.mul [Fintype κ] {A B : Matrix ι κ ℝ} {C D : Matrix κ ν ℝ}
    (h : EntryLE A B) (g : EntryLE C D) (hB : Nonneg B) (hC : Nonneg C) :
    EntryLE (A*C) (B*D) := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact Finset.sum_le_sum fun k _ => mul_le_mul (h i k) (g k j) (hC k j) (hB i k)

namespace Bounds

variable {p m : ℕ} {b : Bounds p m} {S R : Matrix (Fin m) (Fin p) ℝ}

def cap (b : Bounds p m) := 1 + ∑ i, |b.loss.γ i|

def base (b : Bounds p m) : Matrix (Fin m) (Fin m) ℝ := b.cap • 1 - b.loss.D

def K (b : Bounds p m) : Matrix (Vertex p m) (Vertex p m) ℝ :=
  fromBlocks b.A b.U b.V b.base

def T (b : Bounds p m) (S : Matrix (Fin m) (Fin p) ℝ) := b.A + b.U * S

def Q (b : Bounds p m) (S : Matrix (Fin m) (Fin p) ℝ) := b.base + S * b.U

def raw (b : Bounds p m) (S : Matrix (Fin m) (Fin p) ℝ) :=
  b.V + b.base * S + S * b.T S

def step (b : Bounds p m) (S : Matrix (Fin m) (Fin p) ℝ) := b.cap⁻¹ • b.raw S

def iter (b : Bounds p m) : ℕ → Matrix (Fin m) (Fin p) ℝ
  | 0 => 0
  | n+1 => b.step (b.iter n)

theorem cap_pos (b : Bounds p m) : 0 < b.cap := by unfold cap; positivity

theorem cap_gt (b : Bounds p m) (i) : b.loss.γ i < b.cap :=
  (le_abs_self _).trans_lt ((Finset.single_le_sum (f := fun j => |b.loss.γ j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans_lt (lt_add_of_pos_left _ zero_lt_one))

theorem base_eq (b : Bounds p m) :
    b.base = b.loss.B + diagonal (fun i => b.cap - b.loss.γ i) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [base,Loss.D]
    ring
  · simp [base,Loss.D, h]

theorem Valid.base_nn (hb : b.Valid) : Nonneg b.base := by
  rw [base_eq]
  refine Nonneg.add hb.1.2.1 ?_
  intro i j
  by_cases h : i = j
  · subst j
    rw [diagonal_apply_eq]
    exact sub_nonneg.mpr (b.cap_gt i).le
  · simp [h]

theorem Valid.K_nn (hb : b.Valid) : Nonneg b.K := by
  rintro (a|i) (c|j)
  · exact hb.2.1 a c
  · exact hb.2.2.2.1 a j
  · exact hb.2.2.2.2 i c
  · exact hb.base_nn i j

theorem Valid.T_nn (hb : b.Valid) (h : Nonneg S) : Nonneg (b.T S) :=
  Nonneg.add hb.2.1 (Nonneg.mul hb.2.2.2.1 h)

theorem Valid.Q_nn (hb : b.Valid) (h : Nonneg S) : Nonneg (b.Q S) :=
  hb.base_nn.add (h.mul hb.2.2.2.1)

theorem Q_eq (b : Bounds p m) (S : Matrix (Fin m) (Fin p) ℝ) :
    b.Q S = -b.H S + b.cap • 1 := by unfold Q H base; abel

theorem raw_alt (b : Bounds p m) (S : Matrix (Fin m) (Fin p) ℝ) :
    b.raw S = b.V + S * b.A + b.Q S * S := by
  rw [raw,T,Q,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  abel

theorem cap_step (b : Bounds p m) (S : Matrix (Fin m) (Fin p) ℝ) :
    b.cap • b.step S = b.raw S := smul_inv_smul₀ b.cap_pos.ne' _

theorem raw_fixed : b.raw S = b.cap • S ↔ b.loss.D * S = b.V + S * b.A + S * b.U * S := by
  rw [raw,T,base,Matrix.mul_add,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_assoc]
  constructor <;> intro h
  · calc
      _ = b.V + S * b.A + S * (b.U * S) + b.cap • S -
          (b.V + (b.cap • S - b.loss.D * S) + (S * b.A + S * (b.U * S))) := by abel
      _ = _ := by rw [h]; abel
  · rw [h]
    abel

theorem Riccati.fixed (h : b.Riccati S) : b.step S = S := by
  rw [step,raw_fixed.mpr h.2,inv_smul_smul₀ b.cap_pos.ne']

theorem Valid.step_nn (hb : b.Valid) (h : Nonneg S) : Nonneg (b.step S) := by
  intro i a
  exact mul_nonneg (inv_nonneg.mpr b.cap_pos.le)
    ((Nonneg.add (Nonneg.add hb.2.2.2.2 (hb.base_nn.mul h)) (h.mul (hb.T_nn h))) i a)

theorem Valid.step_mono (hb : b.Valid) (hS : Nonneg S) (hR : Nonneg R)
    (h : EntryLE S R) : EntryLE (b.step S) (b.step R) := by
  have ht : EntryLE (b.T S) (b.T R) := (EntryLE.rfl _).add
    ((EntryLE.rfl _).mul h hb.2.2.2.1 hS)
  have hr : EntryLE (b.raw S) (b.raw R) :=
    ((EntryLE.rfl _).add ((EntryLE.rfl _).mul h hb.base_nn hS)).add
      (h.mul ht hR (hb.T_nn hS))
  exact fun i a => mul_le_mul_of_nonneg_left (hr i a) (inv_nonneg.mpr b.cap_pos.le)

theorem Valid.iter_nn (hb : b.Valid) (n) : Nonneg (b.iter n) := by
  induction n with
  | zero => exact fun _ _ => le_rfl
  | succ n ih => exact hb.step_nn ih

theorem Valid.iter_mono (hb : b.Valid) (i a) : Monotone (fun n => b.iter n i a) := by
  have h (n) : EntryLE (b.iter n) (b.iter (n+1)) := by
    induction n with
    | zero => exact hb.iter_nn 1
    | succ n ih => exact hb.step_mono (hb.iter_nn _) (hb.iter_nn _) ih
  exact monotone_nat_of_le_succ fun n => h n i a

theorem Valid.iter_le (hb : b.Valid) (h : b.Riccati S) (n) : EntryLE (b.iter n) S := by
  induction n with
  | zero => exact h.1
  | succ n ih =>
    have h' := hb.step_mono (hb.iter_nn n) h.1 ih
    rw [h.fixed] at h'
    exact h'

def IterBounded (b : Bounds p m) : Prop :=
  ∀ i a, BddAbove (range fun n => b.iter n i a)

def least (b : Bounds p m) : Matrix (Fin m) (Fin p) ℝ :=
  Matrix.of fun i a => ⨆ n, b.iter n i a

theorem IterBounded.entry (h : b.IterBounded) (hb : b.Valid) (i a) :
    Tendsto (fun n => b.iter n i a) atTop (𝓝 (b.least i a)) :=
  tendsto_atTop_ciSup (hb.iter_mono i a) (h i a)

theorem IterBounded.tendsto (h : b.IterBounded) (hb : b.Valid) :
    Tendsto b.iter atTop (𝓝 b.least) := by
  change Tendsto (fun n i a => b.iter n i a) atTop (𝓝 (fun i a => b.least i a))
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun a => h.entry hb i a

theorem IterBounded.least_nn (h : b.IterBounded) (hb : b.Valid) : Nonneg b.least :=
  fun i a => ge_of_tendsto (h.entry hb i a) (Eventually.of_forall fun n => hb.iter_nn n i a)

theorem IterBounded.riccati (h : b.IterBounded) (hb : b.Valid) : b.Riccati b.least := by
  have hc : Continuous b.raw :=
    (continuous_const.add (continuous_const.matrix_mul continuous_id)).add
      (continuous_id.matrix_mul (continuous_const.add (continuous_const.matrix_mul continuous_id)))
  have ht := (h.tendsto hb).comp (tendsto_add_atTop_nat 1)
  refine ⟨h.least_nn hb,raw_fixed.mp ?_⟩
  refine tendsto_nhds_unique ((hc.tendsto _).comp (h.tendsto hb))
    ((ht.const_smul b.cap).congr' ?_)
  exact Eventually.of_forall fun n => b.cap_step (b.iter n)

theorem IterBounded.minimal (h : b.IterBounded) (hb : b.Valid) (hS : b.Riccati S) :
    EntryLE b.least S :=
  fun i a => le_of_tendsto (h.entry hb i a) (Eventually.of_forall fun n => hb.iter_le hS n i a)

end Bounds

end DirectedFastSlow

end
