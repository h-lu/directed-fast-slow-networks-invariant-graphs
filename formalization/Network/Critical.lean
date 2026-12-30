module

public import Network.Ordering

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! At a double endpoint the signed pairing of the lifted right and left
modes vanishes. The corresponding linear functional therefore factors
through the pencil. This supplies the second weight used for uniqueness. -/

theorem vecMul_of_kills_kernel {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (w : ι → ℝ) (h : ∀ x, M *ᵥ x = 0 → w ⬝ᵥ x = 0) :
    ∃ z, z ᵥ* M = w := by
  let L := M.mulVecLin
  let d : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => w ⬝ᵥ x
      map_add' := dotProduct_add w
      map_smul' := fun c x => dotProduct_smul _ _ _ }
  obtain ⟨R,hR⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨g,hg⟩ := (d.comp R).exists_extend
  have he (x) : g (M *ᵥ x) = w ⬝ᵥ x := by
    have hl : M *ᵥ (R (L.rangeRestrict x) - x) = 0 := by
      rw [mulVec_sub, sub_eq_zero]
      exact congrArg Subtype.val (LinearMap.congr_fun hR (L.rangeRestrict x))
    have h₀ := h _ hl
    rw [dotProduct_sub,sub_eq_zero] at h₀
    exact (LinearMap.congr_fun hg (L.rangeRestrict x)).trans h₀
  let z := fun i => g (Pi.single i 1)
  have hz (x : ι → ℝ) : z ⬝ᵥ x = g x := by
    calc
      _ = ∑ i, g (Pi.single i (x i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show (x i : ℝ) = x i • (1:ℝ) by simp, Pi.single_smul, map_smul,
          smul_eq_mul,smul_eq_mul,mul_one,mul_comm]
      _ = _ := by
        rw [← map_sum]
        apply congrArg g
        funext i
        rw [Finset.sum_apply,Fintype.sum_pi_single]
  refine ⟨z,funext fun i => ?_⟩
  rw [← dotProduct_single_one (z ᵥ* M) i,← dotProduct_mulVec,hz,he,dotProduct_single_one]

namespace Bounds

variable {p m : ℕ} {b : Bounds p m} {v : Vertex p m}
  {S : Matrix (Fin m) (Fin p) ℝ} {y : ℝ} {x z : Vertex p m → ℝ}

theorem Valid.kernel_line (hb : b.Valid) {u : b.scc v → ℝ} (hu : ∀ j, 0 < u j)
    (he : b.W v y *ᵥ u = 0) {w} (hw : b.W v y *ᵥ w = 0) : ∃ c : ℝ, w = c • u := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun i => w i / u i)
    Finset.univ_nonempty
  let c := w i / u i
  have hn : 0 ≤ w - c • u := by
    intro j
    exact sub_nonneg.mpr ((le_div_iff₀ (hu j)).mp (hi j (Finset.mem_univ _)))
  refine ⟨c,sub_eq_zero.mp ?_⟩
  by_contra h'
  have hm : b.W v y *ᵥ (w - c • u) = (0:ℝ) • (w - c • u) := by
    rw [mulVec_sub,mulVec_smul,hw,he,smul_zero,zero_smul,sub_zero]
  have hp := hb.W_pos hn h' hm.le i
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,show c = w i / u i from rfl,
    div_mul_cancel₀ _ (hu i).ne',sub_self] at hp
  exact lt_irrefl _ hp

def signPart (b : Bounds p m) (v : Vertex p m) (u : b.scc v → ℝ) :=
  fun j : b.scc v => u j * signV j.val

theorem cancellation (hx : b.SlowRoot S v y x) (hz : b.FastRoot S v y z) :
    b.signPart v (b.portion v z) ⬝ᵥ b.portion v x = 0 := by
  let g := fun j => z j * signV j * x j
  have h : ∑ j, g j = 0 := by
    rw [Fintype.sum_sum_type]
    have h₁ : ∑ a, g (.inl a) = -((fa z ᵥ* S) ⬝ᵥ sl x) := by
      rw [dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : Sum.inl a ∈ b.scc v
      · change sl z a * (-1) * sl x a = _
        rw [hz.match_slow a ha]
        ring
      · simp [g,sl,hx.off _ ha]
    have h₂ : ∑ i, g (.inr i) = fa z ⬝ᵥ S *ᵥ sl x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : Sum.inr i ∈ b.scc v
      · change fa z i * 1 * fa x i = _
        rw [hx.match_fast i hi,mul_one]
      · simp [g,fa,hz.off _ hi]
    rw [h₁,h₂,dotProduct_mulVec,neg_add_cancel]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ b.scc v)] at h
  have ho : ∑ j : {j // j ∉ b.scc v}, g j.val = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [g,hx.off _ j.property]
  rw [ho,add_zero] at h
  exact h

theorem critical_weight (hb : b.Valid) (hx : b.SlowRoot S v y x) (hz : b.FastRoot S v y z) :
    ∃ u : b.scc v → ℝ, 0 ≤ u ∧ u ᵥ* b.W v y = -b.signPart v (b.portion v z) := by
  obtain ⟨u,hu⟩ := vecMul_of_kills_kernel (b.W v y) (b.signPart v (b.portion v z)) (by
    intro w hw
    obtain ⟨a,rfl⟩ := hb.kernel_line (u := b.portion v x) (fun j => hx.pos _ j.property) hx.null hw
    rw [dotProduct_smul,cancellation hx hz,smul_zero])
  obtain ⟨C,hC⟩ := (Set.finite_range fun j : b.scc v => u j / z j).bddAbove
  refine ⟨C • b.portion v z - u,?_,?_⟩
  · intro j
    exact sub_nonneg.mpr ((div_le_iff₀ (hz.pos _ j.property)).mp (hC (mem_range_self j)))
  · rw [sub_vecMul,smul_vecMul,hz.null,smul_zero,hu,zero_sub]

theorem FastRoot.pos_rate [NeZero m] (hz : b.FastRoot S v y z) (hb : b.Valid) : 0 < y := by
  by_cases hv : b.HasSlow v
  · exact hb.slow_lt_rate hz.root.le hv
  · have h := hz.root
    rw [W_fast hv,(hb.W_metzler _ _).shift_sa] at h
    linarith only [h,hb.W_fast_stable hv]

theorem SlowRoot.le_rate (hx : b.SlowRoot b.least v y x) (hb : b.Valid) (ht : b.IterBounded)
    (hv : b.HasSlow v) {r : ℝ} (hr : r ∈ b.rates v) : y ≤ r := by
  let s := {a : Fin p | Sum.inl a ∈ b.scc v}
  have : Nonempty s := Set.nonempty_coe_sort.mpr hv
  let M := (b.T b.least).submatrix (fun a : s => a.val) (fun a : s => a.val)
  let u : s → ℝ := fun a => sl x a
  have hnn := hb.T_nn (ht.least_nn hb)
  have hm : Metzler M := fun i j _ => hnn i j
  have hu : ∀ j, 0 < u j := fun a => hx.pos _ a.property
  have hne : u ≠ 0 := by
    obtain ⟨i⟩ := this
    exact fun h => (hu i).ne' (congrFun h i)
  have he : M *ᵥ u = y • u := by
    have he' : extendZero u = sl x := by
      funext a
      by_cases ha : a ∈ s
      · exact extendZero_mem _ ha
      · exact (extendZero_out u ha).trans (hx.off _ ha).symm
    funext a
    have h := extendZero_mulVec (M := b.T b.least) u a
    rw [he'] at h
    have h' := congrFun hx.eigen a
    rw [cutT,ite_eq_left (show Sum.inl a.val ∈ b.scc v from a.property)] at h'
    exact h.symm.trans h'
  obtain ⟨w,hw⟩ := hb.right_bound (hb.rate_iff.mp hr).1
  refine (hm.pf.2 (fun i => (hu i).le) hne he.ge).trans
    (hm.sa_le (x := fun a => sl w a) (fun a => hw.pos _ a.property) ?_)
  intro a
  exact (hnn.metzler.principal_le hw.sl_nn s a).trans
    (hw.T_le hb (ht.causal hb) (hw.least hb (hb.rate_nn hr) ht) a a.property)

end Bounds

end DirectedFastSlow

end
