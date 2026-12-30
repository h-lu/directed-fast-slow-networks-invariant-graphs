module

public import Network.Shooting
public import Network.ScalarBounds
public import Network.Tail

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! The signed fast variables on the two opposite scalar phase sectors. -/

namespace Example

variable {p m : ℕ} {d : Data p m} {κ σ ζ : ℝ} {I : Set (Fin p)}
  {ψ : Graph (uniform p m 1)} {y : ℝ → State (uniform p m 1)}

def source (d : Data p m) (κ σ : ℝ) (x : Fin p → ℝ) (i : Fin m) :=
  ∑ a, phi σ (x a) * d.gain (ref d κ) i a

def response (d : Data p m) (κ σ ζ : ℝ) (x : Fin p → ℝ) (Y : Fin m → ℝ) (i : Fin m) :=
  -d.loss.γ i * Y i + (trans d σ (ζ • x) *ᵥ Y) i + source d κ σ x i

abbrev offset (d : Data p m) (κ ζ : ℝ) := height (p := p) ζ (0 : Fin 1) (ref d κ)

theorem scalar_speed (hz : Orient ζ) (d : Data p m) (κ σ : ℝ) (I : Set (Fin p))
    (w : State (uniform p m 1)) (i) :
    ζ * fastVal 0 (velocity d.ε (scalarField d κ σ I) w).2 i =
      response d κ σ ζ (ζ • slowVal w.1) (ζ • (fastVal 0 w.2 - ref d κ)) i := by
  change ζ * ((lifted (scalarField d κ σ I) w).2 i 0) = _
  rw [scalarField_fast,response,hz.cancel]
  rcases hz with rfl|rfl
  · simp [scalarG,source]
  · simp only [scalarG,source,neg_smul,one_smul,mulVec_neg,Pi.neg_apply,phi_neg,
      neg_mul,Finset.sum_neg_distrib]
    ring

theorem scalar_deriv (hz : Orient ζ) (hg : OnGraph d.ε (scalarField d κ σ I) ψ y) (t i) :
    HasDerivAt (fun s => offset d κ ζ y s i)
      (response d κ σ ζ (phase ζ y t) (offset d κ ζ y t) i) t := by
  have h := ((fast_deriv (hg.solves.hasDerivAt t) 0 i).sub_const (ref d κ i)).const_mul ζ
  rw [scalar_speed hz] at h
  exact h

variable [NeZero m] {x : Fin p → ℝ} {Y : Fin m → ℝ}

theorem source_nn (hd : d.Valid) (hs : ScalarSize d κ σ) (hx : Sector x) (i) :
    0 ≤ source d κ σ x i :=
  Finset.sum_nonneg fun a _ =>
    mul_nonneg (phi_nonneg hs.small.1 (hx a).1 (hx a).2) (gain_ref_nn hd hs _ _)

theorem source_pos (hd : d.Valid) (hs : ScalarSize d κ σ) (hx : Sector x)
    {i a} (hV : 0 < d.bounds.V i a) (ha : 0 < x a) :
    0 < source d κ σ x i := by
  have hgain := (mul_pos (sub_pos.mpr hs.klt) hV).trans_le (gain_ref_lower hd hs i a)
  exact (mul_pos (phi_pos hs.small.1 ha (hx a).2) hgain).trans_le
    (Finset.single_le_sum (f := fun c => phi σ (x c) * d.gain (ref d κ) i c)
      (fun c _ => mul_nonneg (phi_nonneg hs.small.1 (hx c).1 (hx c).2)
        (gain_ref_nn hd hs i c)) (Finset.mem_univ a))

omit [NeZero m] in
theorem response_lower (hd : d.Valid) (hs : ScalarSize d κ σ) (x : Fin p → ℝ)
    (hY : 0 ≤ Y) (ζ : ℝ) (i) :
    (1-κ)*(d.loss.B *ᵥ Y) i + source d κ σ x i ≤
      response d κ σ ζ x Y i + (d.loss.γ i + κ) * Y i := by
  rw [response]
  linarith only [trans_lower hd hs (ζ • x) hY i]

theorem scalar_sign (hd : d.Valid) (hs : ScalarSize d κ σ) (hz : Orient ζ)
    (hi : Invariant d.ε (scalarField d κ σ I) ψ) (hg : OnGraph d.ε (scalarField d κ σ I) ψ y) :
    PastSign (phase ζ y) (offset d κ ζ y) := by
  intro T hT
  obtain ⟨B,hB⟩ := graph_height_bound hi hg ζ 0 (ref d κ)
  refine past_nonneg hd.radii_pos (fun i => mul_pos hd.2.1 (hd.2.2.1 i))
    ⟨B,fun t _ i => (abs_le.mp (hB t i)).1⟩ (fun t _ => scalar_deriv hz hg t) ?_
  intro t ht a ha hy i he
  unfold response
  refine le_add_of_le_of_nonneg ?_ (source_nn hd hs (hT t ht) _)
  exact contact_lower hd ha hy i he (fun j hj => (trans_off hd hs _ hj).2)
    (fun j => (trans_range hd hs _ _ j).2)

theorem scalar_strict (hd : d.Valid) (hs : ScalarSize d κ σ) (hz : Orient ζ)
    (hi : Invariant d.ε (scalarField d κ σ I) ψ) (hg : OnGraph d.ε (scalarField d κ σ I) ψ y)
    {u} (hu : u ∈ box (Fin p)) (h0 : phase ζ y 0 = corner I u)
    {i a} (hV : 0 < d.bounds.V i a) (ha : a ∈ I) {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ s ≤ T, Sector (phase ζ y s)) :
    0 < offset d κ ζ y T i := by
  have hp (t) (ht : t ≤ T) := scalar_sign hd hs hz hi hg t fun s hst => h s (hst.trans ht)
  have hlo (t) (ht : t ≤ T) :
      source d κ σ (phase ζ y t) i ≤
      response d κ σ ζ (phase ζ y t) (offset d κ ζ y t) i +
      (d.loss.γ i + κ) * offset d κ ζ y t i :=
    (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hs.klt.le)
      (mulVec_nonneg hd.1.2.1 (hp t ht) i))).trans (response_lower hd hs _ (hp t ht) ζ i)
  have hn : (-1:ℝ) < T := lt_of_lt_of_le (by norm_num) hT
  have h1 : 0 < offset d κ ζ y (-1) i := by
    have hx := (scalarField_slow d κ σ I).driven hz hg
    have hl := hx.before hd hs.small hu h0 (show (-1:ℝ) ≤ 0 by norm_num) ha
    have hsrc := source_pos hd hs (h (-1) hn.le) hV (lt_of_lt_of_le (by positivity) hl)
    by_contra! hle
    have he := hle.antisymm (hp (-1) hn.le i)
    have hm : IsLocalMin (fun t => offset d κ ζ y t i) (-1) := by
      filter_upwards [ge_mem_nhds hn] with s hs'
      exact hle.trans (hp s hs' i)
    have heq := hm.hasDerivAt_eq_zero (scalar_deriv hz hg _ i)
    have h' := hsrc.trans_le (hlo _ hn.le)
    rw [he,heq,mul_zero,add_zero] at h'
    exact lt_irrefl _ h'
  have hm := factor_mono (convex_Iic T)
    (g := fun s => offset d κ ζ y s i) (a := d.loss.γ i + κ)
    (fun t _ => scalar_deriv hz hg t i)
    (fun t ht => (source_nn hd hs (h t ht) i).trans (hlo t ht))
  exact pos_of_mul_pos_right ((mul_pos (Real.exp_pos _) h1).trans_le
    (hm hn.le (le_refl T) hn.le)) (Real.exp_pos _).le

end Example

end DirectedFastSlow

end
