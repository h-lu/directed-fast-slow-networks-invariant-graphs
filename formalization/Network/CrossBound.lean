module

public import Network.Cross

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Bounding the remainder by entries for pairs of closer components. -/

namespace Bounds

def Capped (f : ℕ → ℝ) := ∃ C, ∀ n, f n ≤ C

namespace Capped

variable {f g : ℕ → ℝ}

theorem const (x : ℝ) : Capped (fun _ => x) := ⟨x,fun _ => le_rfl⟩

theorem mul (hf : Capped f) (hg : Capped g) (hf' : ∀ n, 0 ≤ f n) (hg' : ∀ n, 0 ≤ g n) :
    Capped (fun n => f n * g n) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  exact ⟨C*D,fun n => mul_le_mul (hC n) (hD n) (hg' n) ((hf' n).trans (hC n))⟩

theorem sum {ι : Type} [Fintype ι] {F : ℕ → ι → ℝ} (h : ∀ i, Capped fun n => F n i) :
    Capped (fun n => ∑ i, F n i) := by
  unfold Capped at h
  choose C hC using h
  exact ⟨∑ i, C i,fun n => Finset.sum_le_sum fun i _ => hC i n⟩

theorem lower (hg : Capped g) {x : ℝ} (hx : 0 < x) (h : ∀ n, f n * x ≤ g n) :
    Capped f := by
  obtain ⟨C,hC⟩ := hg
  exact ⟨C/x,fun n => (le_div_iff₀ hx).mpr ((h _).trans (hC _))⟩

theorem recurrence {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (hd' : d ≤ c)
    (hg : Capped g) (h : ∀ n, c * f (n+1) ≤ (c-d) * f n + g n) : Capped f := by
  obtain ⟨B,hB⟩ := hg
  let C := max (f 0) (B/d)
  have hl : B ≤ C * d := (div_le_iff₀ hd).mp (le_max_right _ _)
  refine ⟨C,?_⟩
  intro n
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    apply (mul_le_mul_iff_right₀ hc).mp
    linarith only [h n,hB n,hl,mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hd')]

end Capped

variable {p m : ℕ} {b : Bounds p m} {v w : Vertex p m} {x z : Vertex p m → ℝ}

def PairBound (b : Bounds p m) (v w : Vertex p m) : Prop :=
  ∀ i, Sum.inr i ∈ b.scc w → ∀ a, Sum.inl a ∈ b.scc v → Capped (fun n => b.iter n i a)

theorem PairBound.col (hb : b.Valid) (h : b.PairBound v w) (hx : b.Supported v x) :
    Capped (fun n => Bounds.col (b.iter n) (sl x) w) := by
  cases w with
  | inl a => exact Capped.const _
  | inr i =>
    change Capped fun n => ∑ a, b.iter n i a * sl x a
    refine Capped.sum fun a => ?_
    by_cases ha : Sum.inl a ∈ b.scc v
    · exact (h i (b.mem_own _) a ha).mul (Capped.const _) (fun n => hb.iter_nn n i a)
        (fun _ => hx.sl_nn a)
    · simp only [sl,hx.off _ ha,mul_zero]
      exact Capped.const _

theorem PairBound.row (hb : b.Valid) (h : b.PairBound v w) (hz : b.Supported w z) :
    Capped (fun n => Bounds.row (b.iter n) (fa z) v) := by
  cases v with
  | inr i => exact Capped.const _
  | inl a =>
    change Capped fun n => ∑ i, fa z i * b.iter n i a
    refine Capped.sum fun i => ?_
    by_cases hi : Sum.inr i ∈ b.scc w
    · exact (Capped.const _).mul (h i hi a (b.mem_own _)) (fun _ => hz.fa_nn i)
        (fun n => hb.iter_nn n i a)
    · simp only [fa,hz.off _ hi,zero_mul]
      exact Capped.const _

theorem cross_capped (hb : b.Valid) (hx : b.Supported v x) (hz : b.Supported w z)
    (hl : ∀ i, b.Before v i → b.PairBound i w)
    (hr : ∀ j, b.Before j w → b.PairBound v j) :
    Capped (fun n => ∑ i, ∑ j, b.cross v w (b.iter n) (fa z) (sl x) i j) := by
  refine Capped.sum fun i => Capped.sum fun j => ?_
  by_cases h : ∀ n, b.cross v w (b.iter n) (fa z) (sl x) i j = 0
  · simp only [h]
    exact Capped.const _
  obtain ⟨n,hn⟩ := not_forall.mp h
  unfold cross at hn
  split at hn
  case isFalse => exact False.elim (hn rfl)
  rename_i h
  obtain ⟨hm,hc⟩ := (mul_ne_zero_iff.mp hn)
  obtain ⟨hr',hk⟩ := (mul_ne_zero_iff.mp hm)
  have hvj := (hb.causal_iter n).col hx.sl_down hc
  have hiw := (hb.causal_iter n).row hz.fa_up hr'
  have hji := hb.follows_K hk
  have hvi := hvj.trans hji
  have hjw := hji.trans hiw
  have hi := hl i ⟨hvi,fun hiv => h.1 ⟨hvi,hiv⟩⟩
  have hj := hr j ⟨hjw,fun hwj => h.2 ⟨hwj,hjw⟩⟩
  simp only [cross,ite_eq_left h]
  exact ((hi.row hb hz).mul (Capped.const _) (fun n => row_nn (hb.iter_nn n) hz.fa_nn i)
    (fun _ => hb.K_nn i j)).mul (hj.col hb hx)
      (fun n => mul_nonneg (row_nn (hb.iter_nn n) hz.fa_nn i) (hb.K_nn i j))
      (fun n => col_nn (hb.iter_nn n) hx.sl_nn j)

theorem Valid.entry_mul (hb : b.Valid) (hx : 0 ≤ x) (n : ℕ) (i a) :
    b.iter n i a * sl x a ≤ (b.iter n *ᵥ sl x) i :=
  Finset.single_le_sum (f := fun k => b.iter n i k * sl x k)
    (fun k _ => mul_nonneg (hb.iter_nn n i k) (hx _)) (Finset.mem_univ a)

theorem Valid.pair_bound [NeZero m] (hb : b.Valid) (hp : b.Passes) (ho : b.Ordered)
    (v w) : b.PairBound v w := by
  revert w
  induction v using b.after_wf.induction with
  | h v ihv =>
    intro w
    induction w using b.before_wf.induction with
    | h w ihw =>
      intro i hi a ha
      by_cases hvw : b.Reaches v w
      · by_cases hwv : b.Reaches w v
        · have hi' : Sum.inr i ∈ b.scc v := ⟨hvw.trans hi.1,hi.2.trans hwv⟩
          obtain ⟨y,hy,hsa⟩ := hb.positive_rate hp v
          obtain ⟨u,hu⟩ := hb.right_bound hsa
          exact Capped.lower (Capped.const (fa u i)) (hu.pos _ ha) fun n =>
            (hb.entry_mul hu.nonneg n i a).trans (hu.iter hb hy.le n i hi')
        · have h : b.Before v w := ⟨hvw,hwv⟩
          obtain ⟨y,hy,r,hr,hyr⟩ := hb.choose_rates hp ho h ⟨i,hi⟩
          have hy' := hb.rate_nn hy
          have hr' := (hb.rate_cap ⟨i,hi⟩ (hb.rate_iff.mp hr).1).le
          obtain ⟨u,hu⟩ := hb.right_bound (hb.rate_iff.mp hy).1
          obtain ⟨z,hz⟩ := hb.left_bound (hb.rate_iff.mp hr).1
          have hc := cross_capped hb hu.toSupported hz.toSupported
            (fun j hj => ihv j hj w) ihw
          have hb' : Capped (fun n => fa z ⬝ᵥ b.iter n *ᵥ sl u) :=
            Capped.recurrence b.cap_pos (sub_pos.mpr hyr) (by linarith only [hy',hr']) hc
              (cross_bound hb h hy' hr' hu hz)
          have hi' : Capped (fun n => (b.iter n *ᵥ sl u) i) := by
            refine Capped.lower hb' (hz.pos _ hi) fun n => ?_
            rw [mul_comm]
            exact Finset.single_le_sum
              (f := fun j => fa z j * (b.iter n *ᵥ sl u) j)
              (fun j _ => mul_nonneg (hz.fa_nn j) (mulVec_nonneg (hb.iter_nn n) hu.sl_nn j))
              (Finset.mem_univ i)
          exact Capped.lower hi' (hu.pos _ ha) (fun n => hb.entry_mul hu.nonneg n i a)
      · refine ⟨0,fun n => le_of_eq (not_ne_iff.mp fun hn => ?_)⟩
        exact hvw ((ha.1.trans (hb.causal_iter n hn)).trans hi.2)

theorem Valid.iter_bounded [NeZero m] (hb : b.Valid) (hp : b.Passes) (ho : b.Ordered) :
    b.IterBounded := by
  intro i a
  obtain ⟨C,hC⟩ := hb.pair_bound hp ho (.inl a) (.inr i) i (b.mem_own _) a (b.mem_own _)
  exact ⟨C,by rintro _ ⟨n,rfl⟩; exact hC n⟩

end Bounds

end DirectedFastSlow

end
