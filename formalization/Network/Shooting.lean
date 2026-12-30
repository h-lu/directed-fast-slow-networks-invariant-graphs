module

public import Network.Sheet
public import Network.DriveBounds

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Shooting from a phase corner on an invariant graph. -/

namespace Example

variable {p m q : ℕ} [NeZero q] {d : Data p m} {σ ζ δ : ℝ} {I : Set (Fin p)}
  {j : Fin q} {c : Fin m → ℝ} {f : Field (uniform p m q)} {ψ : Graph (uniform p m q)}
  {y : ℝ → State (uniform p m q)} {u : Fin p → ℝ}

theorem drive_signed (hz : Orient ζ) (d : Data p m) (σ : ℝ) (I : Set (Fin p))
    (x : Fin p → ℝ) (Y : Fin m → ℝ) (a) :
    ζ * drive d σ I x Y a = drive d σ I (ζ • x) (ζ • Y) a := by
  rcases hz with rfl|rfl
  · simp
  · by_cases ha : a ∈ I
    · simp [drive,input,ha,Finset.sum_neg_distrib]
      ring
    · simp [drive,ha]

theorem SlowRows.speed (hr : SlowRows d σ I j c f) (hz : Orient ζ)
    (w : State (uniform p m q)) (a) :
    ζ * slowVal (velocity d.ε f w).1 a =
      d.ε * drive d σ I (ζ • slowVal w.1) (ζ • (fastVal j w.2 - c)) a := by
  rw [velocity,lifted,hr,slowField_wrap,← drive_signed hz]
  change ζ * (d.ε * drive d σ I (slowVal w.1) (fastVal j w.2 - c) a) = _
  ring

theorem SlowRows.driven (hr : SlowRows d σ I j c f) (hz : Orient ζ)
    (hg : OnGraph d.ε f ψ y) : Driven d σ I (phase ζ y) (height ζ j c y) := by
  intro t a
  have h := (slow_deriv (hg.solves.hasDerivAt t) a).const_mul ζ
  rw [hr.speed hz] at h
  exact h

theorem height_limit {w : State (uniform p m q)} (ht : Tendsto y atTop (𝓝 w)) :
    Tendsto (height ζ j c y) atTop (𝓝 (ζ • (fastVal j w.2 - c))) :=
  ((((cont_fastVal j).continuous.comp continuous_snd).tendsto w |>.comp ht).sub
    (tendsto_const_nhds (x := c))).const_smul _

structure Rest (d : Data p m) (σ ζ : ℝ) (I : Set (Fin p)) (j : Fin q) (c : Fin m → ℝ)
    (f : Field (uniform p m q)) (w : State (uniform p m q)) : Prop where
  zero : velocity d.ε f w = 0
  slow : Sector (ζ • slowVal w.1)
  fast : 0 ≤ ζ • (fastVal j w.2 - c)
  drive_zero : ∀ a, drive d σ I (ζ • slowVal w.1) (ζ • (fastVal j w.2 - c)) a = 0
  vanishes : ∃ a ∈ I, (ζ • slowVal w.1) a = 0

theorem settles (hd : d.Valid) (hs : Small d σ) (hz : Orient ζ)
    (hr : SlowRows d σ I j c f) (hi : Invariant d.ε f ψ) (hf : d.GlobalAnalytic f)
    (hg : OnGraph d.ε f ψ y) (hp : PastSign (phase ζ y) (height ζ j c y))
    (h0 : phase ζ y 0 = corner I u) (hu : ∃ a ∈ I, u a = 1)
    (h : ∀ s, Sector (phase ζ y s)) :
    ∃ w, Tendsto y atTop (𝓝 w) ∧ Rest d σ ζ I j c f w := by
  have hx := hr.driven hz hg
  have ha : Antitone (phase ζ y) := fun s t hst a =>
    hx.decreasing hd hs hp (T := t) (fun r _ => h r) a hst le_rfl hst
  have hb : BddBelow (range (phase ζ y)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨s,rfl⟩ a
    exact (h s a).1
  have ht := tendsto_atTop_ciInf ha hb
  obtain ⟨w,hw,he⟩ := graph_limit hz hi hg ht
  rw [← he] at ht
  have hvel := hg.stationary hi hf.1 hw
  have hx' : Sector (ζ • slowVal w.1) := by
    intro a
    exact isClosed_Icc.mem_of_tendsto (tendsto_pi_nhds.mp ht a)
      (Eventually.of_forall fun s => h s a)
  have hf' : 0 ≤ ζ • (fastVal j w.2 - c) :=
    ge_of_tendsto (height_limit hw) (Eventually.of_forall fun s => hp s fun t _ => h t)
  have heq (a) : drive d σ I (ζ • slowVal w.1) (ζ • (fastVal j w.2 - c)) a = 0 := by
    have h₁ := hr.speed hz w a
    rw [hvel,Prod.fst_zero,slowVal_zero,Pi.zero_apply,mul_zero] at h₁
    exact (mul_eq_zero.mp h₁.symm).resolve_left hd.2.1.ne'
  refine ⟨w,hw,hvel,hx',hf',heq,?_⟩
  obtain ⟨a,haI,hau⟩ := hu
  refine ⟨a,haI,?_⟩
  have hle : (ζ • slowVal w.1) a ≤ phase ζ y 0 a :=
    le_of_tendsto (tendsto_pi_nhds.mp ht a) (by
      filter_upwards [eventually_ge_atTop 0] with s hss
      exact ha hss a)
  rw [h0,corner,ite_eq_left haI,hau] at hle
  have hlt : (ζ • slowVal w.1) a < topPhase := by
    linarith only [hle,Real.pi_pos]
  apply le_antisymm _ (hx' a).1
  by_contra! hpos
  have hD := drive_le hd hs.1 hx' hf' haI
  rw [heq] at hD
  exact (neg_lt_zero.mpr (mul_pos (hd.2.2.2.2.1 a) (H_pos hpos hlt))).not_ge hD

theorem shoot (hd : d.Valid) (hs : Small d σ) (hz : Orient ζ)
    (hr : SlowRows d σ I j c f) (hi : Invariant d.ε f ψ) (hf : d.GlobalAnalytic f)
    (hp : ∀ y, OnGraph d.ε f ψ y → PastSign (phase ζ y) (height ζ j c y))
    (hδ : 0 ≤ δ) (hδ' : δ < topPhase)
    (hexcl : δ = 0 →
      ∀ y, OnGraph d.ε f ψ y → ∀ u ∈ box (Fin p), phase ζ y 0 = corner I u →
        (∀ s, Sector (phase ζ y s)) →
        ∀ w, Tendsto y atTop (𝓝 w) → Rest d σ ζ I j c f w → False) :
    ∃ y, OnGraph d.ε f ψ y ∧ ∃ u ∈ box (Fin p), phase ζ y 0 = corner I u ∧
      ∃ T ≥ 0, (∀ s ≤ T, Sector (phase ζ y s)) ∧ ∀ a ∈ I, phase ζ y T a = δ := by
  obtain ⟨e⟩ := hi.graph_extension hf.1
  let A := fun u => ofSlow m q (ζ • corner I u)
  let tr := fun u => e.flow (A u,ψ (wrap (A u)))
  let X := fun u => phase ζ (tr u)
  have hg (u) : OnGraph d.ε f ψ (tr u) := e.graph_flow hi (fun _ => mem_range_self _) _
  have hx (u) := hr.driven hz (hg u)
  have h0 (u) : X u 0 = corner I u := by
    simp only [X,phase,tr,e.flow_zero,A,slowVal_ofSlow,hz.cancel]
  have hc : Continuous A := by
    have hk : Continuous (corner I) := by
      apply continuous_pi
      intro a
      by_cases ha : a ∈ I
      · simp only [corner,ite_eq_left ha]
        fun_prop
      · simp only [corner,ite_eq_right ha]
        exact continuous_const
    exact (cont_ofSlow m q).continuous.comp (hk.const_smul ζ)
  have hc' : Continuous (fun u : (Fin p → ℝ) × ℝ => tr u.1 u.2) :=
    e.flow_C1.continuous.comp
      (((hc.prodMk (hi.1.comp (continuous_wrap.comp hc))).comp continuous_fst).prodMk continuous_snd)
  have hcont (a) : Continuous (fun u : (Fin p → ℝ) × ℝ => X u.1 u.2 a) :=
    (continuous_apply a).comp
      ((cont_slowVal.continuous.comp (continuous_fst.comp hc')).const_smul ζ)
  have hup (u) (_ : u ∈ box (Fin p)) (a) (ha : a ∈ I) (hu : u a = 0) (t : ℝ) (_ : 0 ≤ t) :
      δ < X u t a := by
    have he : X u 0 a = topPhase := by simp [h0,corner,ha,hu]
    exact hδ'.trans_eq ((hx u).top hd hs he t).symm
  have he (u) (hu : u ∈ box (Fin p)) (hfar : ∃ a ∈ I, u a = 1) :
      ∃ t ≥ 0, ∃ a ∈ I, X u t a < δ := by
    by_contra! h
    have hsec (s) : Sector (X u s) := (hx u).sector hd hs hu (h0 u)
      (T := s) (fun t ht a ha => hδ.trans (h t ht.1 a ha)) s le_rfl
    obtain ⟨w,hw,heq⟩ := settles hd hs hz hr hi hf (hg u) (hp _ (hg u)) (h0 u) hfar hsec
    obtain ⟨a,ha,ha'⟩ := heq.vanishes
    have hlim : Tendsto (fun s => X u s a) atTop (𝓝 ((ζ • slowVal w.1) a)) :=
      tendsto_pi_nhds.mp ((((cont_slowVal.continuous.comp continuous_fst).tendsto w).comp
        hw).const_smul ζ) a
    rw [ha'] at hlim
    have hle : δ ≤ 0 := ge_of_tendsto hlim
      ((eventually_ge_atTop 0).mono fun t ht => h t ht a ha)
    exact hexcl (hle.antisymm hδ) _ (hg u) u hu (h0 u) hsec w hw heq
  have hm (u) (hu : u ∈ box (Fin p)) (T : ℝ) (_ : 0 ≤ T)
      (ht : ∀ t ∈ Icc 0 T, ∀ a ∈ I, δ ≤ X u t a) (a) (_ : a ∈ I) :
      AntitoneOn (fun t => X u t a) (Icc 0 T) :=
    ((hx u).decreasing hd hs (hp _ (hg u)) ((hx u).sector hd hs hu (h0 u)
      (T := T) fun s h a ha => hδ.trans (ht s h a ha)) a).mono Icc_subset_Iic_self
  obtain ⟨u,hu,T,hT,hgT,heT⟩ := simultaneous_arrival hcont hup he hm
  exact ⟨_, hg u,u,hu,h0 u,T,hT,(hx u).sector hd hs hu (h0 u)
    (fun t ht a ha => hδ.trans (hgT t ht a ha)),heT⟩

end Example

end DirectedFastSlow

end
