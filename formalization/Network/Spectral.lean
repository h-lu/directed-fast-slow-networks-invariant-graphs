module

public import Network.Defs
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Diagonal shifts, comparison and inverse positivity for the actual complex spectrum. -/

variable {ι : Type} {M : Matrix ι ι ℝ}

/-- The diagonal is unrestricted. -/
def Metzler (M : Matrix ι ι ℝ) : Prop := ∀ i j, i ≠ j → 0 ≤ M i j

theorem Nonneg.metzler (h : Nonneg M) : Metzler M := fun i j _ => h i j

theorem Metzler.transpose (h : Metzler M) : Metzler Mᵀ :=
  fun i j hij => h j i (Ne.symm hij)

variable [Fintype ι] [DecidableEq ι]

@[simp] theorem sa_transpose (M : Matrix ι ι ℝ) : sa Mᵀ = sa M := by
  unfold sa
  change sSup (Complex.re '' spectrum ℂ (M.map Complex.ofReal)ᵀ) = _
  rw [spectrum_transpose]

theorem Metzler.shift (h : Metzler M) : ∃ c : ℝ, Nonneg (c • 1 + M) := by
  obtain ⟨c, hc⟩ := (Set.finite_range (fun i => -M i i)).bddAbove
  refine ⟨c, fun i j => ?_⟩
  by_cases hij : i = j
  · subst j
    simpa using (neg_le_iff_add_nonneg.mp (hc (mem_range_self i)))
  · simpa [Matrix.one_apply, hij] using h i j hij

theorem eigen_mem_complex {v : ι → ℝ} {r : ℝ}
    (hv : v ≠ 0) (he : M *ᵥ v = r • v) :
    (r : ℂ) ∈ spectrum ℂ (M.map Complex.ofReal) := by
  refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨fun i => (v i : ℂ), ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact fun h => hi (by simpa using congrFun h i)
  · funext i
    simpa [mulVec, dotProduct] using congrArg Complex.ofReal (congrFun he i)

theorem norm_le_of_rad {r : ℝ} (hr : 0 ≤ r)
    (hρ : spectralRadius ℂ (M.map Complex.ofReal) = ENNReal.ofReal r)
    {z : ℂ} (hz : z ∈ spectrum ℂ (M.map Complex.ofReal)) : ‖z‖ ≤ r := by
  rw [← ENNReal.ofReal_le_ofReal_iff hr, ← hρ, spectralRadius_eq_of_unital]
  exact le_iSup₂_of_le z hz (by rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm])

theorem shift_mem_complex {z : ℂ} (hz : z ∈ spectrum ℂ (M.map Complex.ofReal)) (c : ℝ) :
    z + ↑c ∈ spectrum ℂ ((c • 1 + M).map Complex.ofReal) := by
  have eq : (c • 1 + M).map Complex.ofReal =
      algebraMap ℂ (Matrix ι ι ℂ) (↑c) + M.map Complex.ofReal := by
    ext i j
    by_cases he : i = j <;> simp [Algebra.algebraMap_eq_smul_one, he]
  rw [eq, spectrum.add_mem_iff, neg_add_cancel_left]
  exact hz

variable [Nonempty ι]

theorem Metzler.pf (h : Metzler M) :
    (∃ v : ι → ℝ, 0 ≤ v ∧ v ≠ 0 ∧ M *ᵥ v = sa M • v) ∧
    ∀ {v : ι → ℝ} {t : ℝ}, 0 ≤ v → v ≠ 0 → t • v ≤ M *ᵥ v → t ≤ sa M := by
  obtain ⟨c, hc⟩ := h.shift
  obtain ⟨r, hr, hrho, v, hv, hv0, he⟩ := exists_mulVec_eq_smul_of_nonneg hc
  have hv' : M *ᵥ v = (r - c) • v := by
    rw [add_mulVec, smul_mulVec, one_mulVec] at he
    rw [sub_smul, eq_sub_iff_add_eq, add_comm]
    exact he
  have hmax : IsGreatest (Complex.re '' spectrum ℂ (M.map Complex.ofReal)) (r - c) := by
    refine ⟨⟨_, eigen_mem_complex hv0 hv', Complex.ofReal_re _⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hle := (Complex.re_le_norm _).trans (norm_le_of_rad hr hrho (shift_mem_complex hz c))
    simpa [le_sub_iff_add_le] using hle
  rw [show sa M = r - c from hmax.csSup_eq]
  refine ⟨⟨v, hv, hv0, hv'⟩, fun {w t} hw hw0 ht => ?_⟩
  rw [le_sub_iff_add_le, ← ENNReal.ofReal_le_ofReal_iff hr, ← hrho]
  refine ofReal_le_spectralRadius_of_smul_le_mulVec hc hw hw0 ?_
  rw [add_smul, add_comm, add_mulVec, smul_mulVec, one_mulVec]
  exact add_le_add_right ht _

theorem Nonneg.rho_eq_sa (h : Nonneg M) : rho M = sa M := by
  obtain ⟨r, hr, hρ, v, _, hv, he⟩ := exists_mulVec_eq_smul_of_nonneg h
  have hmem := eigen_mem_complex hv he
  have hmax : IsGreatest (Complex.re '' spectrum ℂ (M.map Complex.ofReal)) r :=
    ⟨⟨_, hmem, Complex.ofReal_re _⟩, by
      rintro _ ⟨z, hz, rfl⟩
      exact (Complex.re_le_norm z).trans (norm_le_of_rad hr hρ hz)⟩
  have hmax' : IsGreatest ((fun z : ℂ => ‖z‖) '' spectrum ℂ (M.map Complex.ofReal)) r :=
    ⟨⟨_, hmem, by simp [Real.norm_of_nonneg hr]⟩, by
      rintro _ ⟨z, hz, rfl⟩
      exact norm_le_of_rad hr hρ hz⟩
  exact hmax'.csSup_eq.trans hmax.csSup_eq.symm

theorem Metzler.left_pf (h : Metzler M) :
    ∃ v : ι → ℝ, 0 ≤ v ∧ v ≠ 0 ∧ v ᵥ* M = sa M • v := by
  simpa only [sa_transpose, mulVec_transpose] using h.transpose.pf.1

theorem Metzler.sa_le (h : Metzler M) {x : ι → ℝ} {t : ℝ}
    (hx : ∀ i, 0 < x i) (hx' : M *ᵥ x ≤ t • x) : sa M ≤ t := by
  obtain ⟨v, hv, hv0, he⟩ := h.left_pf
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
  have hpos : 0 < v ⬝ᵥ x := Finset.sum_pos'
    (fun j _ => mul_nonneg (hv j) (hx j).le)
    ⟨i, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (hv i) hi.symm) (hx i)⟩
  have hcmp : v ⬝ᵥ (M *ᵥ x) ≤ v ⬝ᵥ (t • x) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx' j) (hv j)
  rw [dotProduct_mulVec, he, smul_dotProduct, dotProduct_smul] at hcmp
  exact le_of_mul_le_mul_right hcmp hpos

theorem Metzler.sa_lt (h : Metzler M) {x : ι → ℝ} {t : ℝ}
    (hx : ∀ i, 0 < x i) (hx' : ∀ i, (M *ᵥ x) i < t * x i) : sa M < t := by
  obtain ⟨v, hv, hv0, he⟩ := h.left_pf
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
  have hi' : 0 < v i := lt_of_le_of_ne (hv i) hi.symm
  have hpos : 0 < v ⬝ᵥ x := Finset.sum_pos'
    (fun j _ => mul_nonneg (hv j) (hx j).le)
    ⟨i, Finset.mem_univ _, mul_pos hi' (hx i)⟩
  have hcmp : v ⬝ᵥ (M *ᵥ x) < v ⬝ᵥ (t • x) :=
    Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hx' j).le (hv j))
      ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left (hx' i) hi'⟩
  rw [dotProduct_mulVec, he, smul_dotProduct, dotProduct_smul] at hcmp
  exact lt_of_mul_lt_mul_right hcmp hpos.le

omit [Nonempty ι] [DecidableEq ι] in
theorem Metzler.row_mono (h : Metzler M) {x y : ι → ℝ} (hxy : x ≤ y)
    {i : ι} (he : x i = y i) : (M *ᵥ x) i ≤ (M *ᵥ y) i := by
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · subst j
    exact le_of_eq (congrArg (M i i * ·) he)
  · exact mul_le_mul_of_nonneg_left (hxy j) (h i j hij)

theorem Metzler.nonpos_of_mulVec_nonneg (h : Metzler M) (hs : sa M < 0)
    {x : ι → ℝ} (hx : 0 ≤ M *ᵥ x) : x ≤ 0 := by
  let y := x ⊔ 0
  have hy : 0 ≤ y := le_sup_right
  have hy' : (0 : ℝ) • y ≤ M *ᵥ y := by
    rw [zero_smul]
    intro i
    by_cases hi : x i ≤ 0
    · have e : (0 : ι → ℝ) i = y i := (max_eq_right hi).symm
      simpa only [mulVec_zero] using h.row_mono hy e
    · have e : x i = y i := (max_eq_left (le_of_not_ge hi)).symm
      exact (hx i).trans (h.row_mono le_sup_left e)
  have he : y = 0 := by
    by_contra hne
    exact (not_le.mpr hs) (h.pf.2 hy hne hy')
  exact le_sup_left.trans_eq he

theorem Metzler.unit_of_stable (h : Metzler M) (hs : sa M < 0) : IsUnit M := by
  apply (spectrum.zero_notMem_iff ℝ).mp
  intro hz
  obtain ⟨v, hv, he⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hz
  rw [zero_smul] at he
  have hv₁ := h.nonpos_of_mulVec_nonneg hs he.ge
  have hv₂ := h.nonpos_of_mulVec_nonneg hs (x := -v) (by rw [mulVec_neg, he, neg_zero])
  exact hv (le_antisymm hv₁ (neg_nonpos.mp hv₂))

theorem Metzler.positive_of_mulVec_neg (h : Metzler M) (hs : sa M < 0)
    {x : ι → ℝ} (hx : ∀ i, (M *ᵥ x) i < 0) (i : ι) : 0 < x i := by
  have hnn : 0 ≤ x := neg_nonpos.mp <| h.nonpos_of_mulVec_nonneg hs (x := -x) (by
    rw [mulVec_neg, neg_nonneg]
    exact fun j => (hx j).le)
  refine lt_of_le_of_ne (hnn i) fun hi => ?_
  have hle := h.row_mono hnn (i := i) hi
  rw [mulVec_zero] at hle
  exact (hx i).not_ge hle

theorem Metzler.strict_weight (h : Metzler M) (hs : sa M < 0) :
    ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ (∀ i, (M *ᵥ x) i < 0) := by
  let x := M⁻¹ *ᵥ fun _ => -1
  have hx : ∀ i, (M *ᵥ x) i < 0 := by
    unfold x
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (h.unit_of_stable hs)),
      one_mulVec]
    exact fun _ => neg_one_lt_zero
  exact ⟨x, h.positive_of_mulVec_neg hs hx, hx⟩

end DirectedFastSlow

end
