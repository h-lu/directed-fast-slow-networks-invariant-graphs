module

public import Network.CrossBound

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Strict fast stability obtained from left weights at positive rates.
The least solution is taken among all nonnegative solutions. -/

namespace Bounds

variable {p m : ℕ} {b : Bounds p m} {v : Vertex p m}
  {S : Matrix (Fin m) (Fin p) ℝ} {z : Vertex p m → ℝ} {r : ℝ}

theorem Valid.H_metzler (hb : b.Valid) (hs : Nonneg S) : Metzler (-b.H S) := by
  intro i j hij
  have h := hb.Q_nn hs i j
  simpa [Q_eq,hij] using h

theorem LeftBound.global_Q (hz : b.LeftBound v r z) (hb : b.Valid)
    (hr : r ≤ b.cap) (ht : b.IterBounded) (i)
    (hi : ¬ b.Before (.inr i) v) :
    (fa z ᵥ* b.Q b.least) i ≤ (b.cap-r) * fa z i := by
  by_cases h : Sum.inr i ∈ b.scc v
  · exact hz.Q_le hb (ht.causal hb) (hz.least hb hr ht) i h
  · have he : (fa z ᵥ* b.Q b.least) i = 0 := by
      by_contra hn
      have hg := (hb.follows_Q (ht.causal hb)).up hz.fa_up hn
      exact hi ⟨hg,fun h' => h ⟨h',hg⟩⟩
    rw [he]
    exact mul_nonneg (sub_nonneg.mpr hr) (hz.fa_nn _)

theorem IterBounded.stable [NeZero m] (ht : b.IterBounded) (hb : b.Valid) (hp : b.Passes) :
    sa (-b.H b.least) < 0 := by
  have hm := hb.H_metzler (ht.least_nn hb)
  obtain ⟨u,hu,hu',he⟩ := hm.pf.1
  have he' : b.Q b.least *ᵥ u = (sa (-b.H b.least) + b.cap) • u := by
    rw [Q_eq,add_mulVec,smul_mulVec,one_mulVec,he,add_smul]
  by_contra! hsa
  have hv (v : Vertex p m) : ∀ i, Sum.inr i = v → u i = 0 := by
    induction v using b.before_wf.induction with
    | h v ih =>
      intro i hi
      obtain ⟨r,hr,hsa'⟩ := hb.positive_rate hp v
      have hcap := hb.rate_cap (v := v) ⟨i,hi.symm ▸ b.mem_own v⟩ hsa'
      obtain ⟨z,hz⟩ := hb.left_bound hsa'
      have hle : (fa z ᵥ* b.Q b.least) ⬝ᵥ u ≤ ((b.cap-r) • fa z) ⬝ᵥ u := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : b.Before (.inr j) v
        · rw [ih _ hj j rfl,mul_zero,mul_zero]
        · exact mul_le_mul_of_nonneg_right (hz.global_Q hb hcap.le ht j hj) (hu j)
      rw [← dotProduct_mulVec,he',dotProduct_smul,smul_dotProduct,smul_eq_mul,
        smul_eq_mul] at hle
      by_contra hn
      have hpos : 0 < fa z ⬝ᵥ u :=
        Finset.sum_pos' (fun j _ => mul_nonneg (hz.fa_nn j) (hu j))
          ⟨i,Finset.mem_univ i,mul_pos (hz.pos _ (hi.symm ▸ b.mem_own v))
            (lt_of_le_of_ne (hu i) (Ne.symm hn))⟩
      linarith only [(mul_le_mul_iff_left₀ hpos).mp hle,hr,hsa]
  exact hu' (funext fun i => hv _ i rfl)

theorem Valid.least_stable [NeZero m] (hb : b.Valid) (hp : b.Passes) (ho : b.Ordered) :
    b.LeastStable b.least := by
  have ht := hb.iter_bounded hp ho
  exact ⟨ht.riccati hb,fun _ hs => ht.minimal hb hs,ht.stable hb hp⟩

end Bounds

end DirectedFastSlow

end
