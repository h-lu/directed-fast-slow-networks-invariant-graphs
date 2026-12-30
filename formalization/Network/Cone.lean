module

public import Network.IntegratingFactor

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Comparison at componentwise contact. The histories may extend throughout
the infinite past. Only their boundedness is used for the sign conclusion. -/

variable {ι : Type} [Fintype ι]

theorem vector_barrier {a b : ℝ} {g g' : ℝ → ι → ℝ}
    (hd : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun r => g r i) (g' t i) t)
    (h0 : g a ≤ 0)
    (hc : ∀ t ∈ Icc a b, g t ≤ 0 → ∀ i, g t i = 0 → g' t i < 0) :
    ∀ t ∈ Icc a b, g t ≤ 0 := by
  have hcont : ContinuousOn g (Icc a b) :=
    continuousOn_pi.mpr fun i t ht => (hd t ht i).continuousAt.continuousWithinAt
  have hcl : IsClosed ({t | g t ≤ 0} ∩ Icc a b) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le hcont continuousOn_const
  suffices Icc a b ⊆ {t | g t ≤ 0} from fun _ ht => this ht
  apply hcl.Icc_subset_of_forall_mem_nhdsWithin h0
  rintro t ⟨ht,ht'⟩
  change ∀ᶠ r in 𝓝[>] t, ∀ i, g r i ≤ 0
  apply eventually_all.mpr
  intro i
  have h := hd t (Ico_subset_Icc_self ht') i
  rcases (show g t i ≤ 0 from ht i).eq_or_lt with h0 | hlt
  · exact (decreases_right h (hc t (Ico_subset_Icc_self ht') ht i h0)).mono
      fun _ h' => h'.le.trans_eq h0
  · exact h.continuousAt.continuousWithinAt.tendsto.eventually (ge_mem_nhds hlt)

theorem small_common {r d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    ∃ k : ℝ, 0 < k ∧ ∀ i, k * r i < d i := by
  have h : ∀ᶠ k in 𝓝[>] (0:ℝ), ∀ i, k * r i < d i := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun k : ℝ => k * r i) := continuous_id.mul continuous_const
    exact hc.continuousWithinAt.tendsto.eventually (gt_mem_nhds (by simpa using hd i))
  exact (eventually_mem_nhdsWithin.and h).exists

theorem past_nonneg {y y' : ℝ → ι → ℝ} {r d : ι → ℝ} {T : ℝ}
    (hr : ∀ i, 0 < r i) (hd : ∀ i, 0 < d i)
    (hbound : ∃ C, ∀ t ≤ T, ∀ i, -C ≤ y t i)
    (hder : ∀ t ≤ T, ∀ i, HasDerivAt (fun s => y s i) (y' t i) t)
    (hcontact : ∀ t ≤ T, ∀ a : ℝ, a < 0 → a • r ≤ y t →
      ∀ i, y t i = a * r i → -a * d i ≤ y' t i) :
    0 ≤ y T := by
  obtain ⟨k,hk,hsmall⟩ := small_common (r := r) hd
  obtain ⟨B,hB⟩ := hbound
  obtain ⟨C,hC⟩ := (Set.finite_range (fun i => B/r i)).bddAbove
  let A := max C 1
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right _ _)
  have hBA (i) : B ≤ A * r i :=
    (div_le_iff₀ (hr i)).mp ((hC (mem_range_self i)).trans (le_max_left _ _))
  have hsub (s : ℝ) (hs : s ≤ T) (i) :
      -A * Real.exp (-k*(T-s)) * r i ≤ y T i := by
    let a := fun t => -A * Real.exp (-k*(t-s))
    have ha (t) : a t < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hA) (Real.exp_pos _)
    have had (t) : HasDerivAt a (-k * a t) t := by
      unfold a
      convert ((((hasDerivAt_id' t).sub_const s).const_mul (-k)).exp.const_mul (-A)) using 1
      ring
    let g := fun t i => a t * r i - y t i
    let g' := fun t i => -k * a t * r i - y' t i
    have hg (t) (ht : t ∈ Icc s T) (i) : HasDerivAt (fun u => g u i) (g' t i) t :=
      ((had t).mul_const _).fun_sub (hder t ht.2 i)
    have h0 : g s ≤ 0 := by
      intro i
      change a s * r i - y s i ≤ 0
      simp only [a, sub_self, mul_zero, Real.exp_zero, mul_one]
      linarith only [hBA i,hB s hs i]
    have hc (t) (ht : t ∈ Icc s T) (hgt : g t ≤ 0) (j) (hj : g t j = 0) : g' t j < 0 := by
      have ht' : a t • r ≤ y t := fun i => sub_nonpos.mp (hgt i)
      have h := hcontact t ht.2 _ (ha t) ht' j (sub_eq_zero.mp hj).symm
      unfold g'
      linarith only [h,mul_lt_mul_of_pos_left (hsmall j) (neg_pos.mpr (ha t))]
    exact sub_nonpos.mp (vector_barrier hg h0 hc T (right_mem_Icc.mpr hs) i)
  intro i
  have he := (exp_decay (-A) hk).mul_const (r i)
  rw [zero_mul] at he
  apply le_of_tendsto he
  filter_upwards [eventually_ge_atTop 0] with t ht
  simpa using hsub (T-t) (sub_le_self _ ht) i

variable {p m : ℕ} {d : Data p m}

/-- Entrywise domination is used here only at a negative lower contact.
Extra diagonal damping is allowed. -/
theorem contact_lower [NeZero m] (hd : d.Valid)
    {Y : Fin m → ℝ} {N : Matrix (Fin m) (Fin m) ℝ} {a : ℝ}
    (ha : a < 0) (hY : a • d.radii ≤ Y)
    (i) (hi : Y i = a*d.radii i)
    (hl : ∀ j, i ≠ j → 0 ≤ N i j) (hu : ∀ j, N i j ≤ d.loss.B i j) :
    -a * (d.ε * d.f i) ≤ -d.loss.γ i * Y i + (N *ᵥ Y) i := by
  have hn : (d.loss.B *ᵥ (a • d.radii)) i ≤ (N *ᵥ Y) i := by
    simp only [mulVec,dotProduct]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj : (a • d.radii) j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha.le (hd.radii_pos j).le
    apply (mul_le_mul_of_nonpos_right (hu j) hj).trans
    by_cases h : i = j
    · subst j
      exact le_of_eq (congrArg (N i i * ·) hi.symm)
    · exact mul_le_mul_of_nonneg_left (hY j) (hl j h)
  rw [mulVec_smul,Pi.smul_apply,smul_eq_mul] at hn
  rw [hi,← hd.balance]
  linarith only [hn]

end DirectedFastSlow

end
