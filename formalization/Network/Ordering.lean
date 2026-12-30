module

public import Network.LocalRates

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Any bounded iteration forces strictly ordered endpoints on every
path between distinct components. In particular equality is excluded. -/

namespace Bounds

variable {p m : ℕ} [NeZero m] {b : Bounds p m} {v : Vertex p m}
  {S : Matrix (Fin m) (Fin p) ℝ}

def portion (b : Bounds p m) (v : Vertex p m) (u : Vertex p m → ℝ) :=
  fun j : b.scc v => u j.val

structure SlowRoot (b : Bounds p m) (S : Matrix (Fin m) (Fin p) ℝ)
    (v : Vertex p m) (y : ℝ) (u : Vertex p m → ℝ) : Prop extends b.Supported v u where
  rate : y ∈ b.rates v
  eigen : b.cutT v S (sl u) = y • sl u
  match_fast : ∀ i, Sum.inr i ∈ b.scc v → fa u i = (S *ᵥ sl u) i
  null : b.W v y *ᵥ b.portion v u = 0

structure FastRoot (b : Bounds p m) (S : Matrix (Fin m) (Fin p) ℝ)
    (v : Vertex p m) (y : ℝ) (u : Vertex p m → ℝ) : Prop extends b.Supported v u where
  rate : y ∈ b.rates v
  eigen : b.cutQ v S (fa u) = (b.cap-y) • fa u
  match_slow : ∀ a, Sum.inl a ∈ b.scc v → sl u a = (fa u ᵥ* S) a
  null : b.portion v u ᵥ* b.W v y = 0
  root : sa (b.W v y) = 0

omit [NeZero m] in
theorem portion_extend (u : b.scc v → ℝ) : b.portion v (extendZero u) = u :=
  funext fun j => extendZero_mem _ j.property

theorem Riccati.slow_rate (hs : b.Riccati S) (hb : b.Valid) (hc : b.Causal S)
    (hv : b.HasSlow v) :
    ∃ y u, b.SlowRoot S v y u := by
  obtain ⟨y,x,hx,hn,hc',he⟩ := hb.slow_pf hs.1 hv
  let u := fun j : b.scc v => col S x j.val
  have hu : 0 ≤ u := fun j => col_nn hs.1 hx j
  have hne : u ≠ 0 := by
    obtain ⟨a,ha⟩ := Function.ne_iff.mp hn
    exact fun h => ha (congrFun h ⟨.inl a,hc' ha⟩)
  have heq : b.W v y *ᵥ u = (0:ℝ) • u := by
    rw [zero_smul]
    exact hb.kernel_right (hc.col hc'.down) (hs.col_kernel hb hc hc' he)
  have hp := hb.W_pos hu hne heq.le
  have hW : sa (b.W v y) = 0 :=
    le_antisymm ((hb.W_metzler v y).sa_le hp heq.le) ((hb.W_metzler v y).pf.2 hu hne heq.ge)
  have hu' : sl (extendZero u) = x := by
    funext a
    by_cases ha : Sum.inl a ∈ b.scc v
    · exact extendZero_mem u ha
    · exact (extendZero_out u ha).trans (not_ne_iff.mp (fun h => ha (hc' h))).symm
  refine ⟨y,extendZero u,supported_extend hp,hb.root_rate hW,by rw [hu',he],?_,?_⟩
  · intro i hi
    rw [hu']
    exact extendZero_mem u hi
  · rw [portion_extend,heq,zero_smul]

theorem Riccati.fast_rate (hs : b.Riccati S) (hb : b.Valid) (hc : b.Causal S)
    (hv : b.HasFast v) :
    ∃ r u, b.FastRoot S v r u := by
  obtain ⟨r,z,hz,hn,hc',he⟩ := hb.fast_pf hs.1 hv
  let u := fun j : b.scc v => row S z j.val
  have hu : 0 ≤ u := fun j => row_nn hs.1 hz j
  have hne : u ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact fun h => hi (congrFun h ⟨.inr i,hc' hi⟩)
  have heq : u ᵥ* b.W v r = (0:ℝ) • u := by
    rw [zero_smul]
    exact hb.kernel_left (hc.row hc'.up) (hs.row_kernel hb hc hc' he)
  have hp := hb.W_left_pos hu hne heq.le
  have he' : (b.W v r)ᵀ *ᵥ u = (0:ℝ) • u := by rw [mulVec_transpose, heq]
  have hm := (hb.W_metzler v r).transpose
  have hW : sa (b.W v r) = 0 := by
    rw [← sa_transpose]
    exact le_antisymm (hm.sa_le hp he'.le) (hm.pf.2 hu hne he'.ge)
  have hu' : fa (extendZero u) = z := by
    funext i
    by_cases hi : Sum.inr i ∈ b.scc v
    · exact extendZero_mem u hi
    · exact (extendZero_out u hi).trans (not_ne_iff.mp (fun h => hi (hc' h))).symm
  refine ⟨r,extendZero u,supported_extend hp,hb.root_rate hW,by rw [hu',he],?_,?_,hW⟩
  · intro a ha
    rw [hu']
    exact extendZero_mem u ha
  · rw [portion_extend,heq,zero_smul]

theorem IterBounded.ordered (ht : b.IterBounded) (hb : b.Valid) (hp : b.Passes) :
    b.Ordered := by
  refine hb.ordered_of_pair ?_ hp
  intro v w h hv hw
  have hs := ht.riccati hb
  obtain ⟨y,x,hx⟩ := hs.slow_rate hb (ht.causal hb) hv
  obtain ⟨r,z,hz⟩ := hs.fast_rate hb (ht.causal hb) hw
  exact ⟨y,hx.rate,r,hz.rate,cross_strict hs hb h hx.toSupported hz.toSupported hv hw
    hx.eigen hz.eigen⟩

end Bounds

end DirectedFastSlow

end
