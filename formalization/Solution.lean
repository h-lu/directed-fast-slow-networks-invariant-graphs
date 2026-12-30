module

public import Network.Existence
public import Network.ScalarExit
public import Network.FastStep

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-- Theorem 1.3, including the prescribed product of Definition 1.1 and the
separate sufficient statement for arbitrary given positive radii (p. 7). -/
theorem theorem_1_3 (p m : ℕ) (hp : 0 < p) (hm : 0 < m) :
    (∀ d : Data p m, d.Valid →
      (∀ n : Dims p m, ∀ f : Field n, d.Admissible f → Forward d.ε f (d.product n)) ∧
      ((∀ n : Dims p m, ∀ f : Field n, d.Admissible f →
         ∃ ψ, InProduct d.ε f (d.product n) ψ) ↔ d.bounds.Passes) ∧
      (d.bounds.Passes → ∀ n : Dims p m,
        ExistenceEstimate n d.ε (d.product n) d.Admissible) ∧
      (¬ d.bounds.Passes → ∃ f : Field (scalar p m),
        d.Admissible f ∧ d.GlobalAnalytic f ∧ ¬ ∃ ψ, Invariant d.ε f ψ)) ∧
    (∀ b : Bounds p m, b.Valid → b.Passes →
      ∀ r : Fin m → ℝ, (∀ i, 0 < r i) → ∀ n : Dims p m, ∀ center : Fast n,
        ExistenceEstimate n 1 (balls center r) (b.OnProduct (balls center r))) := by
  let _ : NeZero p := ⟨hp.ne'⟩
  let _ : NeZero m := ⟨hm.ne'⟩
  constructor
  · intro d hd
    refine ⟨fun _ _ hf => hf.forward hd, ⟨?_,hd.class_exists⟩,hd.existence,
      hd.analytic_obstruction⟩
    intro h
    by_contra hn
    obtain ⟨f,hf,_,hno⟩ := hd.analytic_obstruction hn
    obtain ⟨ψ,hψ⟩ := h _ f hf
    exact hno ⟨ψ,hψ.1⟩
  · exact fun _ hb => hb.existence

/-- Theorem 1.4. Under (1.10) only the distinct-component ordering (1.11)
is required, even for C¹. The given-product clause is sufficient only. -/
theorem theorem_1_4 (p m : ℕ) (hp : 0 < p) (hm : 0 < m) :
    (∀ d : Data p m, d.Valid → d.bounds.Passes →
      ((∀ n : Dims p m, ∀ f : Field n, d.Admissible f →
         ∃ ψ, InProduct d.ε f (d.product n) ψ ∧ GraphLip ψ) ↔ d.bounds.Ordered) ∧
      (d.bounds.Ordered → ∃ S, d.bounds.LeastStable S ∧
        (∀ n : Dims p m, ∀ f : Field n, d.Admissible f →
          RegularityEstimate d.bounds S d.ε (d.product n) f) ∧
        ∃ f : Field (planar p m), d.AnalyticMember f ∧
          ∃ ψ, InProduct d.ε f (d.product (planar p m)) ψ ∧ d.Attains S f ψ) ∧
      (¬ d.bounds.Ordered → ∃ f : Field (planar p m), d.AnalyticMember f ∧
        ∃ ψ, InProduct d.ε f (d.product (planar p m)) ψ ∧
          ∃ x, f x (ψ x) = 0 ∧ NotLipAt ψ x)) ∧
    (∀ b : Bounds p m, b.Valid → b.Passes → b.Ordered →
      ∃ S, b.LeastStable S ∧ ∀ r : Fin m → ℝ, (∀ i, 0 < r i) →
        ∀ n : Dims p m, ∀ center : Fast n, ∀ f : Field n,
          b.OnProduct (balls center r) f → RegularityEstimate b S 1 (balls center r) f) := by
  let _ : NeZero p := ⟨hp.ne'⟩
  let _ : NeZero m := ⟨hm.ne'⟩
  constructor
  · intro d hd hpass
    obtain ⟨σ,hs⟩ := Example.plane_size_exists hd
    have hf := Example.plane_member hd hs.small
    obtain ⟨_,_,_,_,hall⟩ := hd.existence hpass (Example.uniform p m 2)
    obtain ⟨ψ,hi,hu,_⟩ := hall _ (Example.plane_global hd hs.small).admissible
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro h
      by_contra hn
      obtain ⟨φ,hφ,hL⟩ := h _ _ (Example.plane_global hd hs.small).admissible
      rw [hu φ hφ] at hL
      obtain ⟨K,hK,hL⟩ := hL
      obtain ⟨y,_,hy⟩ := Example.plane_not_lip hd hpass hn hs hi (K+1)
        (add_pos_of_nonneg_of_pos hK zero_lt_one) 1 zero_lt_one
      exact hy.not_ge ((hL 0 y).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))
    · intro ho n f h
      obtain ⟨φ,hφ,hL,_⟩ := hd.regularity hpass ho n f h
      exact ⟨φ,hφ,hL⟩
    · intro ho
      exact ⟨d.bounds.least,hd.bounds_valid.least_stable hpass ho,hd.regularity hpass ho,
        Example.planeField d σ,hf,ψ,hi,Example.plane_attains hd hpass ho hs hi⟩
    · intro hn
      have h0 := Example.plane_graph_rest hd hpass hs.small hi
      exact ⟨Example.planeField d σ,hf,ψ,hi,0,
        (congrArg (Example.planeField d σ 0) h0).trans (Example.plane_rest hd σ),
        Example.plane_not_lip hd hpass hn hs hi⟩
  · intro b hb hpass ho
    exact ⟨b.least,hb.least_stable hpass ho,hb.regularity hpass ho⟩

end DirectedFastSlow

end

