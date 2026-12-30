module

public import Network.Histories

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Simultaneous arrival. Use the minima on a common finite time interval as
Brouwer coordinates. This avoids making a choice of a first hitting label. -/

namespace Example

variable {ι : Type} [Fintype ι]

def box (ι : Type) : Set (ι → ℝ) := Icc 0 1

omit [Fintype ι] in
theorem mem_box {u : ι → ℝ} : u ∈ box ι ↔ ∀ j, u j ∈ Icc (0:ℝ) 1 :=
  ⟨fun h j => ⟨h.1 j,h.2 j⟩,fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩

theorem cube_zero {I : Set ι} {g : (ι → ℝ) → ι → ℝ} (hg : ∀ j, Continuous fun u => g u j)
    (hl : ∀ u ∈ box ι, ∀ j ∈ I, u j = 0 → 0 < g u j)
    (hr : ∀ u ∈ box ι, (∃ j ∈ I, u j = 1) → ∃ j ∈ I, g u j < 0) :
    ∃ u ∈ box ι, ∀ j ∈ I, g u j = 0 := by
  let f := fun u j => max 0 (min 1 (u j + g u j))
  have hcont : Continuous f :=
    continuous_pi fun j => continuous_const.max
      (continuous_const.min ((continuous_apply j).add (hg j)))
  have hne : (box ι).Nonempty := ⟨0,mem_box.mpr fun _ => ⟨le_rfl,zero_le_one⟩⟩
  have hm : MapsTo f (box ι) (box ι) :=
    fun _ _ => mem_box.mpr fun _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  obtain ⟨u,hu,he⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    isCompact_Icc (convex_Icc _ _) hne hcont.continuousOn hm
  have hfix (j) : max 0 (min 1 (u j + g u j)) = u j := congrFun he j
  have hpos (j) (hj : j ∈ I) : 0 < u j := by
    refine lt_of_le_of_ne (hu.1 j) fun h => ?_
    have hg' := hl u hu j hj h.symm
    have h' := hfix j
    change (0 : ℝ) = u j at h
    rw [← h,zero_add] at h'
    exact (lt_max_of_lt_right (lt_min zero_lt_one hg')).ne' h'
  have hle (j) (hj : j ∈ I) : 0 ≤ g u j := by
    by_contra! h
    have hh : max 0 (min 1 (u j + g u j)) < u j := max_lt (hpos j hj)
      (min_lt_of_right_lt (add_lt_of_neg_right _ h))
    exact hh.ne (hfix j)
  have hlt (j) (hj : j ∈ I) : u j < 1 := by
    refine lt_of_le_of_ne (hu.2 j) fun h => ?_
    obtain ⟨k,hk,hg'⟩ := hr u hu ⟨j,hj,h⟩
    exact hg'.not_ge (hle k hk)
  refine ⟨u,hu,fun j hj => le_antisymm (le_of_not_gt fun h => ?_) (hle j hj)⟩
  have hh : u j < max 0 (min 1 (u j + g u j)) := lt_max_of_lt_right (lt_min (hlt j hj) (lt_add_of_pos_right _ h))
  exact hh.ne' (hfix j)

/-- A box of starting states with distinguished frozen faces. No time of first
arrival is assumed continuous. -/
theorem simultaneous_arrival {I : Set ι} {δ : ℝ} {x : (ι → ℝ) → ℝ → ι → ℝ}
    (hc : ∀ a, Continuous (fun u : (ι → ℝ) × ℝ => x u.1 u.2 a))
    (hupper : ∀ u ∈ box ι, ∀ a ∈ I, u a = 0 → ∀ t ≥ 0, δ < x u t a)
    (hexit : ∀ u ∈ box ι, (∃ a ∈ I, u a = 1) → ∃ t ≥ 0, ∃ a ∈ I, x u t a < δ)
    (hmono : ∀ u ∈ box ι, ∀ T ≥ 0, (∀ t ∈ Icc 0 T, ∀ a ∈ I, δ ≤ x u t a) →
      ∀ a ∈ I, AntitoneOn (fun t => x u t a) (Icc 0 T)) :
    ∃ u ∈ box ι, ∃ T ≥ 0, (∀ t ∈ Icc 0 T, ∀ a ∈ I, δ ≤ x u t a) ∧
      ∀ a ∈ I, x u T a = δ := by
  let D := box ι ∩ ⋃ a : I, {u : ι → ℝ | u a = 1}
  have hD : IsCompact D := isCompact_Icc.inter_right
    (isClosed_iUnion_of_finite fun a => isClosed_eq (continuous_apply a.val) continuous_const)
  let V := fun T : ℝ => {u | ∃ t ∈ Icc 0 T, ∃ a ∈ I, x u t a < δ}
  have hV (T) : IsOpen (V T) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro u ⟨t,ht,a,ha,h⟩
    have h' : Continuous (fun u => x u t a) := (hc a).comp (continuous_id.prodMk continuous_const)
    filter_upwards [(h'.tendsto u).eventually (gt_mem_nhds h)] with w hw
    exact ⟨t,ht,a,ha,hw⟩
  have hm : Monotone V := by
    rintro s t hst u ⟨r,hr,h⟩
    exact ⟨r,⟨hr.1,hr.2.trans hst⟩,h⟩
  have hcov : D ⊆ ⋃ T, V T := by
    rintro u ⟨hu,h⟩
    obtain ⟨a,ha⟩ := mem_iUnion.mp h
    obtain ⟨t,ht,h'⟩ := hexit u hu ⟨a,a.property,ha⟩
    exact mem_iUnion.mpr ⟨t,t,right_mem_Icc.mpr ht,h'⟩
  obtain ⟨T,hT⟩ := hD.elim_directed_cover V hV hcov
    (fun a b => ⟨max a b,hm (le_max_left _ _),hm (le_max_right _ _)⟩)
  let S := max T 0
  have hs : 0 ≤ S := le_max_right _ _
  let m := fun u a => sInf ((fun t => x u t a) '' Icc 0 S)
  have hm' (u a) : IsCompact ((fun t => x u t a) '' Icc 0 S) :=
    isCompact_Icc.image ((hc a).comp (continuous_const.prodMk continuous_id))
  have hmin (u a) : ∃ t ∈ Icc 0 S, x u t a = m u a :=
    (hm' u a).sInf_mem ((nonempty_Icc.mpr hs).image _)
  have hl (u a t) (ht : t ∈ Icc 0 S) : m u a ≤ x u t a :=
    csInf_le (hm' u a).bddBelow ⟨t,ht,rfl⟩
  have hmcont (a) : Continuous (fun u => m u a) :=
    isCompact_Icc.continuous_sInf (f := fun u t => x u t a) (hc a)
  obtain ⟨u,hu,hzero⟩ := cube_zero (I := I) (g := fun u a => m u a - δ)
    (fun a => (hmcont a).sub continuous_const)
    (by
      intro u hu a ha he
      obtain ⟨t,ht,h⟩ := hmin u a
      exact sub_pos.mpr (h ▸ hupper u hu a ha he t ht.1))
    (by
      rintro u hu ⟨a,ha,he⟩
      have huD : u ∈ D := ⟨hu,mem_iUnion.mpr ⟨⟨a,ha⟩,he⟩⟩
      obtain ⟨t,ht,j,hj,hx⟩ := hm (le_max_left T 0) (hT huD)
      exact ⟨j,hj,sub_neg.mpr ((hl u j t ht).trans_lt hx)⟩)
  have hstay : ∀ t ∈ Icc 0 S, ∀ a ∈ I, δ ≤ x u t a :=
    fun t ht a ha => (sub_eq_zero.mp (hzero a ha)).symm.le.trans (hl u a t ht)
  refine ⟨u,hu,S,hs,hstay,fun a ha => ?_⟩
  obtain ⟨t,ht,h⟩ := hmin u a
  exact le_antisymm ((hmono u hu S hs hstay a ha ht (right_mem_Icc.mpr hs) ht.2).trans_eq
    (h.trans (sub_eq_zero.mp (hzero a ha)))) (hstay S (right_mem_Icc.mpr hs) a ha)

end Example

end DirectedFastSlow

end
