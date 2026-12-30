module

public import Network.ScalarRest

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Lower bounds on the actual vector field near the limiting equilibrium. -/

namespace Example

variable {p m : ℕ} {d : Data p m} {κ σ ζ τ : ℝ} {x : Fin p → ℝ} {Y : Fin m → ℝ}

theorem slope_lower {g : ℝ → ℝ} (hg : HasDerivAt g 1 0) (h0 : g 0 = 0) (hk : 0 < κ) :
    ∀ᶠ z in 𝓝 (0:ℝ), 0 ≤ z → (1-κ) * z ≤ g z := by
  have h := hg.tendsto_slope.eventually (le_mem_nhds (show 1-κ < 1 by linarith))
  filter_upwards [eventually_nhdsWithin_iff.mp h] with z hz hz'
  rcases hz'.eq_or_lt with h|h
  · simp [← h,h0]
  apply (le_div_iff₀ h).mp
  simpa [slope_def_field,h0] using hz (show z ≠ 0 from h.ne')

structure LocalLower (κ σ : ℝ) (x : Fin p → ℝ) (Y : Fin m → ℝ) : Prop where
  diag : ∀ a, (1-κ) * x a ≤ H (x a)
  off : ∀ a, (1-κ) * x a ≤ phi σ (x a)
  chi : ∀ a, 1-κ ≤ gate (x a)
  fast : ∀ i, (1-κ) * Y i ≤ sat σ (Y i)

theorem late_lower (hk : 0 < κ) (hs : 0 < σ)
    {x : ℝ → Fin p → ℝ} {Y : ℝ → Fin m → ℝ}
    (hx : ∀ t, 0 ≤ x t) (hy : ∀ t, 0 ≤ Y t)
    (ht : Tendsto x atTop (𝓝 0)) (hT : Tendsto Y atTop (𝓝 0)) :
    ∀ᶠ t in atTop, LocalLower κ σ (x t) (Y t) := by
  have h₁ := slope_lower (show HasDerivAt H 1 0 by simpa using H_deriv 0) H_zero hk
  have h₂ := slope_lower (show HasDerivAt (phi σ) 1 0 by simpa [hs] using phi_deriv hs 0)
    (phi_zero _) hk
  have h₃ : ∀ᶠ t in 𝓝 (0:ℝ), 1-κ ≤ gate t :=
    (gate_Cω.continuous.tendsto _).eventually
      (le_mem_nhds (by rw [gate_zero]; linarith only [hk]))
  have h₄ := slope_lower (show HasDerivAt (sat σ) 1 0 by simpa [hs] using sat_deriv hs 0)
    (sat_zero _) hk
  have hp : ∀ᶠ t in atTop, ∀ a, (1-κ)*x t a ≤ H (x t a) ∧
      (1-κ)*x t a ≤ phi σ (x t a) ∧ 1-κ ≤ gate (x t a) := by
    refine eventually_all.mpr fun a => ?_
    filter_upwards [(tendsto_pi_nhds.mp ht a).eventually (h₁.and (h₂.and h₃))] with t h
    exact ⟨h.1 (hx t a),h.2.1 (hx t a),h.2.2⟩
  have hq : ∀ᶠ t in atTop, ∀ i, (1-κ)*Y t i ≤ sat σ (Y t i) := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [(tendsto_pi_nhds.mp hT i).eventually h₄] with t h
    exact h (hy t i)
  filter_upwards [hp,hq] with t hp' hq'
  exact ⟨fun a => (hp' a).1,fun a => (hp' a).2.1,fun a => (hp' a).2.2,hq'⟩

theorem input_lower (hd : d.Valid) (h : LocalLower κ σ x Y) (a) :
    (1-κ) * ((∑ c,offL d a c * x c) + (d.P *ᵥ Y) a) ≤ input d σ x Y a := by
  simp only [input,mulVec,dotProduct,mul_add,Finset.mul_sum]
  apply add_le_add
  · refine Finset.sum_le_sum fun c _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.off c) (offL_nn hd a c)
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.fast i) (hd.2.2.2.2.2.1 a i)

theorem diag_offL (d : Data p m) (x : Fin p → ℝ) (a) :
    (d.L *ᵥ x) a = d.L a a * x a + ∑ c, offL d a c * x c := by
  simp only [mulVec,dotProduct]
  conv_rhs =>
    lhs
    rw [← Finset.sum_ite_eq' Finset.univ a (fun c => d.L a c * x c) |>.trans
      (ite_eq_left (Finset.mem_univ a))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c = a <;> simp [offL,hc]

theorem drive_lower (hd : d.Valid) (hs : ScalarSize d κ σ) (hτ : 2*κ ≤ τ)
    (hx : Sector x) (hY : 0 ≤ Y) (h : LocalLower κ σ x Y)
    {I : Set (Fin p)} {a} (ha : a ∈ I) :
    (1-τ) * ((d.bounds.A *ᵥ x) a + (d.bounds.U *ᵥ Y) a) ≤
      -(d.ε * drive d σ I x Y a) := by
  let r := (∑ c, offL d a c * x c) + (d.P *ᵥ Y) a
  have hr : 0 ≤ r :=
    add_nonneg (Finset.sum_nonneg fun c _ => mul_nonneg (offL_nn hd a c) (hx c).1)
      (mulVec_nonneg hd.2.2.2.2.2.1 (fun i => hY i) a)
  have ho : (1-τ) * r ≤ gate (x a) * input d σ x Y a := by
    calc
      _ ≤ (1-κ) * ((1-κ) * r) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by nlinarith only [hτ,sq_nonneg κ]) hr
      _ ≤ _ := mul_le_mul (h.chi a) (input_lower hd h a)
        (mul_nonneg (sub_nonneg.mpr hs.klt.le) hr) (gate_bounds _).1
  have hD : (1-τ) * (d.L a a * x a) ≤ d.L a a * H (x a) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (by linarith only [hτ,hs.kpos]) (hx a).1).trans (h.diag a))
      (hd.2.2.2.2.1 a).le
  change (1-τ) * (((d.ε • d.L) *ᵥ x) a + ((d.ε • d.P) *ᵥ Y) a) ≤ _
  rw [smul_mulVec,smul_mulVec,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    diag_offL,drive,ite_eq_left ha,mul_neg,neg_neg,← mul_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hd.2.1.le
  rw [add_assoc,mul_add]
  exact add_le_add hD ho

variable [NeZero m]

theorem source_lower (hd : d.Valid) (hs : ScalarSize d κ σ) (hτ : 2*κ ≤ τ)
    (hx : Sector x) (h : LocalLower κ σ x Y) (i) :
    (1-τ) * (d.bounds.V *ᵥ x) i ≤ source d κ σ x i := by
  simp only [source,mulVec,dotProduct,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hv := hd.bounds_valid.2.2.2.2 i a
  calc
    _ ≤ ((1-κ)*(1-κ)) * (d.bounds.V i a * x a) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hτ,sq_nonneg κ]) (mul_nonneg hv (hx a).1)
    _ = ((1-κ) * x a) * ((1-κ) * d.bounds.V i a) := by ring
    _ ≤ _ := mul_le_mul (h.off a) (gain_ref_lower hd hs i a)
      (mul_nonneg (sub_nonneg.mpr hs.klt.le) hv) (phi_nonneg hs.small.1 (hx a).1 (hx a).2)

theorem response_late (hd : d.Valid) (hs : ScalarSize d κ σ) (hτ : 2*κ ≤ τ)
    (hx : Sector x) (hY : 0 ≤ Y) (h : LocalLower κ σ x Y) (ζ : ℝ) (i) :
    (1-τ) * ((d.bounds.V *ᵥ x) i + (d.loss.B *ᵥ Y) i) -
      (d.loss.γ i + τ) * Y i ≤ response d κ σ ζ x Y i := by
  have hk : κ ≤ τ := by linarith only [hs.kpos,hτ]
  linarith only [response_lower hd hs x hY ζ i,source_lower hd hs hτ hx h i,
    mul_le_mul_of_nonneg_right hk (show 0 ≤ Y i from hY i),
    mul_le_mul_of_nonneg_right hk (show 0 ≤ (d.loss.B *ᵥ Y) i from mulVec_nonneg hd.1.2.1 hY i)]

theorem late_ineq (hd : d.Valid) (hs : ScalarSize d κ σ) (hτ : 2*κ ≤ τ)
    (hx : Sector x) (hY : 0 ≤ Y) (h : LocalLower κ σ x Y) (ζ : ℝ)
    {v j : Vertex p m} (hj : j ∈ d.bounds.scc v) :
    (1-τ) * (d.bounds.influence *ᵥ Sum.elim x Y) j -
      (d.bounds.damping j + τ) * Sum.elim x Y j ≤ signV j *
      Sum.elim (fun a => d.ε * drive d σ (active d.bounds v) x Y a)
        (response d κ σ ζ x Y) j := by
  rw [Bounds.influence,fromBlocks_mulVec]
  cases j with
  | inl a =>
    rw [Bounds.damping_slow,zero_add,signV_slow,neg_one_mul]
    exact (sub_le_self _ (mul_nonneg (by linarith only [hτ,hs.kpos]) (hx a).1)).trans
      (drive_lower hd hs hτ hx hY h (I := active d.bounds v) (a := a) hj)
  | inr i =>
    rw [Bounds.damping_fast,signV_fast,one_mul]
    exact response_late hd hs hτ hx hY h ζ i

end Example

end DirectedFastSlow

end
