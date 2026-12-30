module

public import Network.Lengths

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! The positive clauses of Theorem 1.3 for both types of product. -/

variable {p m : ℕ} [NeZero m] {n : Dims p m} {f : Field n}
variable {b : Bounds p m} {d : Data p m}

/-- The given-product clause of Theorem 1.3. -/
theorem Bounds.Valid.existence (hb : b.Valid) (hp : b.Passes)
    (r : Fin m → ℝ) (hr : ∀ i, 0 < r i) (n : Dims p m) (z : Fast n) :
    ExistenceEstimate n 1 (balls z r) (b.OnProduct (balls z r)) := by
  obtain ⟨C,c,hC,hc,h⟩ := hb.terminal_bound hp r
  have hn : (balls z r).Nonempty := by
    refine ⟨z, ?_⟩
    rw [balls_eq]
    exact fun i => Metric.mem_closedBall_self (hr i).le
  refine ⟨C,c,hC,hc,fun f hf => ?_⟩
  obtain ⟨e⟩ := exists_extension 1 hf.1 (compact_balls _ _)
  exact e.graph_from_comparison hf.2.1 (compact_balls _ _) hn (h n z f hf) hc

theorem Data.Admissible.fast_product (hf : d.Admissible f) (hd : d.Valid) :
    d.bounds.OnProduct (d.product n) (rescale d.ε f) := hf.onProduct hd (hf.forward hd)

/-- The prescribed-product existence, uniqueness, characterization and attraction clause. -/
theorem Data.Valid.existence (hd : d.Valid) (hp : d.bounds.Passes) (n : Dims p m) :
    ExistenceEstimate n d.ε (d.product n) d.Admissible := by
  obtain ⟨C,c,hC,hc,h⟩ := hd.bounds_valid.existence hp d.radii hd.radii_pos n 0
  refine ⟨C,c,hC,hc,fun f hf => ?_⟩
  simpa only [inProduct_rescale, past_rescale, solves_rescale, Data.product] using
    h _ (hf.fast_product hd)

theorem Data.Valid.class_exists (hd : d.Valid) (hp : d.bounds.Passes)
    (n : Dims p m) (f : Field n) (hf : d.Admissible f) :
    ∃ ψ, InProduct d.ε f (d.product n) ψ := by
  obtain ⟨_,_,_,_,h⟩ := hd.existence hp n
  obtain ⟨ψ,hψ,_⟩ := h f hf
  exact ⟨ψ,hψ⟩

end DirectedFastSlow

end
