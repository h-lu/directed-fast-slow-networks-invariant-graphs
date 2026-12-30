module

public import Network.DiagonalBounds

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Endpoint order as a choice of two admissible rates.
Only a component containing a fast site needs an upper bound. -/

namespace Bounds

variable {p m : ℕ} {b : Bounds p m} {v w : Vertex p m} {y z : ℝ}

theorem Valid.rate_nn (hb : b.Valid) (hy : y ∈ b.rates v) : 0 ≤ y := by
  obtain ⟨hs,hn⟩ := hb.rate_iff.mp hy
  by_cases h : b.HasSlow v
  · exact (hb.slow_lt_rate hs h).le
  · exact hn h

theorem Valid.lower_le (hb : b.Valid) (hy : y ∈ b.rates v) : b.lower v ≤ y :=
  csInf_le ⟨0, fun _ h => hb.rate_nn h⟩ hy

theorem Valid.rate_cap (hb : b.Valid) (hf : b.HasFast v)
    (hy : sa (b.W v y) ≤ 0) : y < b.cap := by
  obtain ⟨i,hi⟩ := hf
  have h := ((hb.W_metzler v y).diag_le ⟨.inr i,hi⟩).trans hy
  rw [W_diag] at h
  change b.loss.B i i + (1 * y - b.loss.γ i) ≤ 0 at h
  rw [hb.1.2.2.1] at h
  linarith only [h,b.cap_gt i]

theorem Valid.rates_bdd (hb : b.Valid) (hf : b.HasFast v) : BddAbove (b.rates v) :=
  ⟨b.cap,fun _ hy => (hb.rate_cap hf (hb.rate_iff.mp hy).1).le⟩

theorem Valid.le_upper (hb : b.Valid) (hy : y ∈ b.rates v) : (y : WithTop ℝ) ≤ b.upper v := by
  by_cases hf : b.HasFast v
  · rw [upper,ite_eq_left hf,WithTop.coe_le_coe]
    exact le_csSup (hb.rates_bdd hf) hy
  · simp [upper,hf]

theorem Valid.rates_nonempty [NeZero m] (hb : b.Valid) (hp : b.Passes) (v) :
    (b.rates v).Nonempty := by
  obtain ⟨y,hy,hsa⟩ := hb.positive_rate hp v
  exact ⟨y,hb.rate_iff.mpr ⟨hsa,fun _ => hy.le⟩⟩

theorem Valid.choose_rates [NeZero m] (hb : b.Valid) (hp : b.Passes)
    (ho : b.Ordered) (h : b.Before v w) (hf : b.HasFast w) :
    ∃ y ∈ b.rates v, ∃ z ∈ b.rates w, y < z := by
  have h' := ho v w h.1 h.2
  rw [upper,ite_eq_left hf,WithTop.coe_lt_coe,lower] at h'
  obtain ⟨y,hy,hy'⟩ := exists_lt_of_csInf_lt (hb.rates_nonempty hp v) h'
  exact ⟨y,hy,exists_lt_of_lt_csSup (hb.rates_nonempty hp w) hy'⟩

theorem Valid.ordered_of_pair (hb : b.Valid)
    (h : ∀ v w, b.Before v w → b.HasSlow v → b.HasFast w →
      ∃ y ∈ b.rates v, ∃ z ∈ b.rates w, y < z)
    [NeZero m] (hp : b.Passes) : b.Ordered := by
  intro v w hvw hwv
  by_cases hf : b.HasFast w
  · by_cases hs : b.HasSlow v
    · obtain ⟨y,hy,z,hz,hyz⟩ := h v w ⟨hvw,hwv⟩ hs hf
      exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr (hb.lower_le hy))
        (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hyz) (hb.le_upper hz))
    · have h0 : 0 ∈ b.rates v := hb.rate_iff.mpr ⟨(hb.W_fast_stable hs).le,fun _ => le_rfl⟩
      obtain ⟨z,hz,hsa⟩ := hb.positive_rate hp w
      have hz' := hb.rate_iff.mpr ⟨hsa,fun _ => hz.le⟩
      exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr (hb.lower_le h0))
        (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hz) (hb.le_upper hz'))
  · simp [upper,hf]

theorem after_wf (b : Bounds p m) : WellFounded (fun u v => b.Before v u) := by
  let r := fun u v => b.Before v u
  let : Std.Irrefl r := ⟨fun _ h => h.2 h.1⟩
  let : IsTrans _ r := ⟨fun _ _ _ h h' => ⟨h'.1.trans h.1,fun g => h'.2 (h.1.trans g)⟩⟩
  exact Finite.wellFounded_of_trans_of_irrefl r

end Bounds

end DirectedFastSlow

end
