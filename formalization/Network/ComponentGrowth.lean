module

public import Network.GrowthBarrier

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Choose growth rates separately for each terminal component. Only a path
between distinct components is used to lower a predecessor's growth rate. -/

namespace Bounds

variable {p m : ℕ} [NeZero m] {b : Bounds p m} {v w : Vertex p m}
  {y : ℝ} {z : Vertex p m → ℝ}

theorem predecessor_growth (hb : b.Valid) (ht : b.IterBounded)
    (hv : b.HasFast v) (hz : b.FastRoot b.least v y z) (w) (h : b.Before w v) :
    ∃ r < y, ∀ a, Sum.inl a ∈ b.scc w → b.Grows (.inl a) r := by
  induction w using b.before_wf.induction with
  | h w ih =>
    by_cases hw : b.HasSlow w
    · have h' (a) (ha : b.Before (.inl a) w) : ∃ s < y, b.Grows (.inl a) s := by
        obtain ⟨s,hs,hg⟩ := ih _ ha ⟨ha.1.trans h.1,fun hh => ha.2 (h.1.trans hh)⟩
        exact ⟨s,hs,hg _ (b.mem_own _)⟩
      obtain ⟨s,hs,hg⟩ := b.common_below w y h'
      obtain ⟨t,x,hx⟩ := (ht.riccati hb).slow_rate hb (ht.causal hb) hw
      have hlt := cross_strict (ht.riccati hb) hb h hx.toSupported hz.toSupported hw hv
        hx.eigen hz.eigen
      obtain ⟨r,hr,hr'⟩ := exists_between (max_lt hs hlt)
      exact ⟨r,hr',slow_growth hb ht ((le_max_left _ _).trans_lt hr) hx.rate
        ((le_max_right _ _).trans hr.le) hg⟩
    · exact ⟨y-1,by linarith,fun a ha => False.elim (hw ⟨a,ha⟩)⟩

structure GrowthChoice (b : Bounds p m) (v : Vertex p m) where
  y : ℝ
  r : ℝ
  z : Vertex p m → ℝ
  fast : b.FastRoot b.least v y z
  le : r ≤ y
  grows : ∀ j ∈ b.scc v, b.Grows j r
  critical : r = y → ∃ x, b.SlowRoot b.least v y x

theorem Valid.growth_choice (hb : b.Valid) (ht : b.IterBounded) (hv : b.HasFast v) :
    Nonempty (b.GrowthChoice v) := by
  obtain ⟨y,z,hz⟩ := (ht.riccati hb).fast_rate hb (ht.causal hb) hv
  obtain ⟨s,hs,he⟩ := b.common_below v y (by
    intro a ha
    obtain ⟨r,hr,hg⟩ := predecessor_growth hb ht hv hz _ ha
    exact ⟨r,hr,hg _ (b.mem_own _)⟩)
  have hslow : ∃ r, s < r ∧ r ≤ y ∧
      (∀ a, Sum.inl a ∈ b.scc v → b.Grows (.inl a) r) ∧
      (r = y → ∃ x, b.SlowRoot b.least v y x) := by
    by_cases h : b.HasSlow v
    · obtain ⟨t,x,hx⟩ := (ht.riccati hb).slow_rate hb (ht.causal hb) h
      rcases (hx.le_rate hb ht h hz.rate).eq_or_lt with heq|hlt
      · subst t
        exact ⟨y,hs,le_rfl,slow_growth hb ht hs hz.rate le_rfl he,fun _ => ⟨x,hx⟩⟩
      · obtain ⟨r,hr,hr'⟩ := exists_between (max_lt hs hlt)
        have hsr := (le_max_left _ _).trans_lt hr
        exact ⟨r,hsr,hr'.le,slow_growth hb ht hsr hx.rate ((le_max_right _ _).trans hr.le) he,
          fun h => False.elim (hr'.ne h)⟩
    · obtain ⟨r,hr,hr'⟩ := exists_between hs
      exact ⟨r,hr,hr'.le,fun a ha => False.elim (h ⟨a,ha⟩),fun h => False.elim (hr'.ne h)⟩
  obtain ⟨r,hr,hr',hg,hc⟩ := hslow
  refine ⟨⟨y,r,z,hz,hr',?_,hc⟩⟩
  rintro (a|i) hj
  · exact hg _ hj
  · apply fast_growth hb ht
    intro a ha
    have ha' := ha.trans hj.2
    by_cases hv : b.Reaches v (.inl a)
    · exact hg a ⟨hv,ha'⟩
    · exact (he a ⟨ha',hv⟩).mono hr.le

end Bounds

end DirectedFastSlow

end
