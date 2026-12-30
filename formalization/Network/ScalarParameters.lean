module

public import Network.DriveBounds

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! The scalar obstruction uses a slightly smaller reference displacement
at every vertex. The slack in the forcing pays for the coefficient shifts. -/

namespace Example

variable {p m : ℕ} {d : Data p m} {κ σ : ℝ}

def ref (d : Data p m) (κ : ℝ) : Fin m → ℝ := (1-κ) • d.radii
def mass (d : Data p m) (i j : Fin m) := ∑ a, d.C a i j
def cost (d : Data p m) (κ : ℝ) (i : Fin m) :=
  ∑ a, (d.ε * d.u i a + (d.C a *ᵥ ref d κ) i)

def trans (d : Data p m) (σ : ℝ) (x : Fin p → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => d.loss.B i j + ∑ a, (phi σ (x a) - σ) * d.C a i j

structure ScalarSize (d : Data p m) (κ σ : ℝ) : Prop where
  small : Small d σ
  kpos : 0 < κ
  klt : κ < 1
  force : ∀ i, σ * cost d κ i ≤ κ * (d.ε * d.f i)
  diag : ∀ i, 2 * σ * mass d i i ≤ κ
  off : ∀ i j, i ≠ j → 2 * σ * mass d i j ≤ κ * d.loss.B i j

theorem scalar_size_exists (hd : d.Valid) (hk : 0 < κ) (hk' : κ < 1) :
    ∃ σ : ℝ, ScalarSize d κ σ := by
  have h₁ : ∀ᶠ σ in 𝓝[>] 0, ∀ i, σ * cost d κ i ≤ κ * (d.ε * d.f i) := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun σ => σ * cost d κ i) := continuous_id.mul continuous_const
    exact hc.continuousWithinAt.tendsto.eventually (ge_mem_nhds (by
      simpa using mul_pos hk (mul_pos hd.2.1 (hd.2.2.1 i))))
  have h₂ : ∀ᶠ σ in 𝓝[>] 0, ∀ i, 2 * σ * mass d i i ≤ κ := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun σ => 2 * σ * mass d i i) :=
      (continuous_const.mul continuous_id).mul continuous_const
    exact hc.continuousWithinAt.tendsto.eventually (ge_mem_nhds (by simpa))
  have h₃ : ∀ᶠ σ in 𝓝[>] 0, ∀ i j, i ≠ j → 2 * σ * mass d i j ≤ κ * d.loss.B i j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · simp [hij]
    rcases (hd.1.2.1 i j).eq_or_lt with hzero | hpos
    · have hc := fun a => hd.2.2.2.2.2.2.2.2 a i j hij hzero.symm
      simp [mass, hc, ← hzero]
    · have hc : Continuous (fun σ => 2 * σ * mass d i j) :=
        (continuous_const.mul continuous_id).mul continuous_const
      filter_upwards [hc.continuousWithinAt.tendsto.eventually
        (ge_mem_nhds (by simpa using mul_pos hk hpos : (2:ℝ) * 0 * mass d i j < κ * d.loss.B i j))]
        with σ hσ
      exact fun _ => hσ
  obtain ⟨σ,hσ,h₁',h₂',h₃'⟩ := ((eventually_small hd).and (h₁.and (h₂.and h₃))).exists
  exact ⟨σ,hσ,hk,hk',h₁',h₂',h₃'⟩

theorem ref_nonneg [NeZero m] (hd : d.Valid) (hs : ScalarSize d κ σ) :
    0 ≤ ref d κ := fun i => mul_nonneg (sub_nonneg.mpr hs.klt.le) (hd.radii_pos i).le

theorem gain_ref_lower [NeZero m] (hd : d.Valid) (hs : ScalarSize d κ σ) (i a) :
    (1-κ) * d.bounds.V i a ≤ d.gain (ref d κ) i a := by
  rw [Data.gain,ref,mulVec_smul,Data.radii,mulVec_smul]
  change (1-κ) * (d.ε * (d.u i a + (d.C a *ᵥ d.h) i)) ≤
    d.ε * d.u i a + (1-κ) * (d.ε * (d.C a *ᵥ d.h) i)
  linarith only [mul_nonneg hs.kpos.le (mul_nonneg hd.2.1.le (hd.2.2.2.2.2.2.1 i a))]

theorem gain_ref_nn [NeZero m] (hd : d.Valid) (hs : ScalarSize d κ σ) (i a) :
    0 ≤ d.gain (ref d κ) i a :=
  (mul_nonneg (sub_nonneg.mpr hs.klt.le)
    (hd.bounds_valid.2.2.2.2 i a)).trans (gain_ref_lower hd hs i a)

theorem trans_range (hd : d.Valid) (hs : ScalarSize d κ σ) (x : Fin p → ℝ) (i j) :
    d.loss.B i j - 2 * σ * mass d i j ≤ trans d σ x i j ∧ trans d σ x i j ≤ d.loss.B i j := by
  simp only [trans, Matrix.of_apply,mass, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  constructor
  · refine add_le_add_right (Finset.sum_le_sum fun a _ => ?_) _
    rw [← neg_mul]
    apply mul_le_mul_of_nonneg_right _ (hd.2.2.2.2.2.2.2.1 a i j)
    linarith only [(abs_le.mp (phi_abs hs.small.1 (x a))).1]
  · refine add_le_of_nonpos_right (Finset.sum_nonpos fun a _ => ?_)
    exact mul_nonpos_of_nonpos_of_nonneg
      (by linarith only [(abs_le.mp (phi_abs hs.small.1 (x a))).2])
      (hd.2.2.2.2.2.2.2.1 a i j)

theorem trans_diag (hd : d.Valid) (hs : ScalarSize d κ σ) (x : Fin p → ℝ) (i) :
    -κ ≤ trans d σ x i i ∧ trans d σ x i i ≤ 0 := by
  have h := trans_range hd hs x i i
  rw [hd.1.2.2.1 i] at h
  exact ⟨le_trans (by linarith only [hs.diag i]) h.1, h.2⟩

theorem trans_off (hd : d.Valid) (hs : ScalarSize d κ σ) (x : Fin p → ℝ)
    {i j} (hij : i ≠ j) :
    (1-κ)*d.loss.B i j ≤ trans d σ x i j ∧ 0 ≤ trans d σ x i j := by
  have h := trans_range hd hs x i j
  have hl : (1-κ)*d.loss.B i j ≤ trans d σ x i j := by linarith only [h.1,hs.off i j hij]
  exact ⟨hl,(mul_nonneg (sub_nonneg.mpr hs.klt.le) (hd.1.2.1 i j)).trans hl⟩

theorem trans_lower (hd : d.Valid) (hs : ScalarSize d κ σ) (x : Fin p → ℝ)
    {Y : Fin m → ℝ} (hy : 0 ≤ Y) (i) :
    (1-κ)*(d.loss.B *ᵥ Y) i - κ * Y i ≤ (trans d σ x *ᵥ Y) i := by
  have h : ∀ j, (1-κ)*d.loss.B i j - Matrix.diagonal (fun _ => κ) i j ≤ trans d σ x i j := by
    intro j
    by_cases he : i = j
    · subst j
      simpa [hd.1.2.2.1 i] using (trans_diag hd hs x i).1
    · simpa [he] using (trans_off hd hs x he).1
  have h' : (((1-κ) • d.loss.B - Matrix.diagonal (fun _ => κ)) *ᵥ Y) i ≤
      (trans d σ x *ᵥ Y) i :=
    by
      simp only [mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_right (h j) (hy j)
  rw [sub_mulVec,Pi.sub_apply,smul_mulVec,mulVec_diagonal] at h'
  exact h'

end Example

end DirectedFastSlow

end
