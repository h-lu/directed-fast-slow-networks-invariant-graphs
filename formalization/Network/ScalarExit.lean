module

public import Network.ScalarLocal

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! A trajectory from the far face which never exits would give a bounded
positive tail in a failed component. -/

namespace Example

variable {p m : ℕ} [NeZero m] {d : Data p m} {v : Vertex p m}
  {κ σ ζ τ : ℝ} {ψ : Graph (uniform p m 1)} {y : ℝ → State (uniform p m 1)}
  {u : Fin p → ℝ}

theorem scalar_limits (hd : d.Valid) (hs : ScalarSize d κ σ) (hz : Orient ζ)
    (hg : OnGraph d.ε (scalarField d κ σ (active d.bounds v)) ψ y)
    (h0 : phase ζ y 0 = corner (active d.bounds v) u)
    {w} (hw : Tendsto y atTop (𝓝 w))
    (hr : Rest d σ ζ (active d.bounds v) 0 (ref d κ)
      (scalarField d κ σ (active d.bounds v)) w) :
    Tendsto (phase ζ y) atTop (𝓝 0) ∧ Tendsto (offset d κ ζ y) atTop (𝓝 0) := by
  have ht : Tendsto (phase ζ y) atTop (𝓝 (ζ • slowVal w.1)) :=
    (((cont_slowVal.continuous.comp continuous_fst).tendsto w).comp hw).const_smul _
  have hfast (i) : response d κ σ ζ (ζ • slowVal w.1) (ζ • (fastVal 0 w.2 - ref d κ)) i = 0 := by
    rw [← scalar_speed hz d κ σ (active d.bounds v),hr.zero,Prod.snd_zero,fastVal_zero,
      Pi.zero_apply,mul_zero]
  have hout (a) (ha : a ∉ active d.bounds v) : (ζ • slowVal w.1) a = 0 := by
    have hx := (scalarField_slow d κ σ (active d.bounds v)).driven hz hg
    exact tendsto_nhds_unique (tendsto_pi_nhds.mp ht a)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun t => (hx.inactive h0 ha t).symm))
  obtain ⟨hx0,hY0⟩ := rest_zero hd hs hr.slow hr.fast hr.drive_zero hfast hr.vanishes hout
  rw [← hx0, ← hY0]
  exact ⟨ht,height_limit hw⟩

theorem scalar_exit (hd : d.Valid) (hs : ScalarSize d κ σ) (hz : Orient ζ)
    (hv : d.bounds.Mixed v) (hτ : 2*κ ≤ τ) (htail : IsEmpty (Tail d.bounds v τ))
    (hi : Invariant d.ε (scalarField d κ σ (active d.bounds v)) ψ)
    (hg : OnGraph d.ε (scalarField d κ σ (active d.bounds v)) ψ y)
    (hu : u ∈ box (Fin p)) (h0 : phase ζ y 0 = corner (active d.bounds v) u)
    (hsec : ∀ s, Sector (phase ζ y s))
    {w} (hw : Tendsto y atTop (𝓝 w))
    (hr : Rest d σ ζ (active d.bounds v) 0 (ref d κ)
      (scalarField d κ σ (active d.bounds v)) w) : False := by
  let x := phase ζ y
  let Y := offset d κ ζ y
  have hx (t) : 0 ≤ x t := fun a => (hsec t a).1
  have hY (t) : 0 ≤ Y t := scalar_sign hd hs hz hi hg t fun s _ => hsec s
  obtain ⟨ht,hT⟩ := scalar_limits hd hs hz hg h0 hw hr
  obtain ⟨t₀,hlate⟩ := eventually_atTop.1 (late_lower hs.kpos hs.small.1 hx hY ht hT)
  let s := max t₀ 0
  have hs' : 0 ≤ s := le_max_right _ _
  have hl (t) (ht : 0 ≤ t) := hlate (t+s) ((le_max_left _ _).trans (le_add_of_nonneg_left ht))
  obtain ⟨i,hi',a,ha,hV⟩ := mixed_edge hv
  obtain ⟨B,hB⟩ := graph_height_bound hi hg ζ 0 (ref d κ)
  apply htail.false
  refine ⟨(fun t => Sum.elim (x (t+s)) (Y (t+s))),
    (fun t => Sum.elim (fun a => d.ε * drive d σ (active d.bounds v) (x (t+s)) (Y (t+s)) a)
      (response d κ σ ζ (x (t+s)) (Y (t+s)))), ?_,?_,?_,?_,?_⟩
  · rintro t _ (c|k)
    · exact hx _ _
    · exact hY _ _
  · refine ⟨max topPhase B,?_⟩
    rintro t _ (c|k) _
    · exact (hsec (t+s) c).2.trans (le_max_left _ _)
    · exact ((abs_le.mp (hB (t+s) k)).2).trans (le_max_right _ _)
  · refine ⟨i,hi',?_⟩
    rw [zero_add]
    exact scalar_strict hd hs hz hi hg hu h0 hV ha hs' (fun t _ => hsec t)
  · rintro t _ (c|k)
    · have h := ((scalarField_slow d κ σ (active d.bounds v)).driven hz hg (t+s) c).comp
        t ((hasDerivAt_id' t).add_const s)
      rw [mul_one] at h
      exact h
    · have h := (scalar_deriv hz hg (t+s) k).comp t ((hasDerivAt_id' t).add_const s)
      rw [mul_one] at h
      exact h
  · exact fun t ht j hj => late_ineq hd hs hτ (hsec _) (hY _) (hl t ht) ζ hj

theorem arrive_zero (hd : d.Valid) (hs : ScalarSize d κ σ) (hz : Orient ζ)
    (hv : d.bounds.Mixed v) (hτ : 2*κ ≤ τ) (htail : IsEmpty (Tail d.bounds v τ))
    (hi : Invariant d.ε (scalarField d κ σ (active d.bounds v)) ψ)
    {i a} (ha : a ∈ active d.bounds v) (hV : 0 < d.bounds.V i a) :
    0 < ζ * (fastVal 0 (ψ 0) i - ref d κ i) := by
  obtain ⟨y,hg,u,hu,h0,T,hT,hsec,he⟩ := shoot hd hs.small hz
    (scalarField_slow d κ σ (active d.bounds v)) hi (scalar_global hd hs _)
    (fun _ => scalar_sign hd hs hz hi) le_rfl topPhase_pos
    (fun _ _ hg _ hu h0 hsec _ hw hr =>
      scalar_exit hd hs hz hv hτ htail hi hg hu h0 hsec hw hr)
  have hx : phase ζ y T = 0 := by
    funext c
    by_cases hc : c ∈ active d.bounds v
    · exact he c hc
    · exact ((scalarField_slow d κ σ _).driven hz hg).inactive h0 hc T
  have he' : (y T).1 = 0 := by
    rw [← recover_lift hz y T,hx,smul_zero]
    rfl
  have ht := scalar_strict hd hs hz hi hg hu h0 hV ha hT hsec
  rw [offset,height,hg.stays,he',wrap_zero] at ht
  exact ht

end Example

theorem Data.Valid.analytic_obstruction {p m : ℕ} [NeZero m] {d : Data p m} (hd : d.Valid)
    (hn : ¬ d.bounds.Passes) :
    ∃ f : Field (scalar p m), d.Admissible f ∧ d.GlobalAnalytic f ∧ ¬ ∃ ψ, Invariant d.ε f ψ := by
  obtain ⟨v,hv⟩ := Bounds.fails_of_not_passes hn
  obtain ⟨τ,hτ,hτ',ht⟩ := Tail.exclude hd.bounds_valid hv
  obtain ⟨σ,hs⟩ := Example.scalar_size_exists hd (half_pos hτ)
    (show τ/2 < 1 by linarith only [hτ'])
  let I := Example.active d.bounds v
  have hg := Example.scalar_global hd hs I
  refine ⟨Example.scalarField d (τ/2) σ I,hg.admissible,hg,?_⟩
  rintro ⟨ψ,hi⟩
  obtain ⟨i,_,a,ha,hV⟩ := Example.mixed_edge hv.1
  have h := Example.arrive_zero hd hs (ζ := 1) (Or.inl rfl) hv.1
    (by linarith : 2*(τ/2) ≤ τ) ht hi ha hV
  have h' := Example.arrive_zero hd hs (ζ := -1) (Or.inr rfl) hv.1
    (by linarith : 2*(τ/2) ≤ τ) ht hi ha hV
  linarith only [h,h']

end DirectedFastSlow

end
