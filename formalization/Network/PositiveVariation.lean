module

public import Network.Slope
public import Network.Ordering

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! A positive backward variation must dominate every full-network
Riccati iterate. This also detects equality of endpoints across components. -/

theorem lower_on_ray {g g' : ℝ → ℝ} {t c d : ℝ} (hc : 0 < c)
    (hd : ∀ s ≥ t, HasDerivAt g (g' s) s)
    (hn : ∀ s ≥ t, 0 ≤ g s) (hle : ∀ s ≥ t, g' s ≤ c * (g s - d)) : d ≤ g t := by
  have hm := factor_anti (convex_Ici t) (g := fun s => g s - d) (g' := g') (a := -c)
    (fun s hs => (hd s hs).sub_const d) (fun s hs => by linarith only [hle s hs])
  have he : 0 ≤ Real.exp (-c*t) * (g t - d) := by
    refine le_of_tendsto (exp_decay (-d) hc) ?_
    filter_upwards [eventually_ge_atTop t] with s hs
    apply le_trans _ (hm (le_refl t) hs hs)
    rw [mul_comm (-d)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hn s hs]) (Real.exp_pos _).le
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he (Real.exp_pos _))

namespace Bounds

variable {p m : ℕ} {b : Bounds p m} {S : Matrix (Fin m) (Fin p) ℝ}
  {X : ℝ → Fin p → ℝ} {Y : ℝ → Fin m → ℝ}

theorem Valid.step_bound (hb : b.Valid) (hs : Nonneg S) {x : Fin p → ℝ} {y : Fin m → ℝ}
    (hle : S *ᵥ x ≤ y) :
    b.loss.D *ᵥ y - b.V *ᵥ x - S *ᵥ (b.A *ᵥ x + b.U *ᵥ y) ≤
      b.cap • (y - b.step S *ᵥ x) := by
  have h := mulVec_mono (hb.Q_nn hs) hle
  rw [smul_sub,← smul_mulVec,cap_step,raw_alt,add_mulVec,← mulVec_mulVec]
  apply le_trans _ (sub_le_sub_left (add_le_add_right h ((b.V + S * b.A) *ᵥ x)) (b.cap • y))
  rw [Q,base,add_mulVec,add_mulVec,sub_mulVec,smul_mulVec,one_mulVec,mulVec_add,
    ← mulVec_mulVec,← mulVec_mulVec]
  exact le_of_eq (by abel)

structure PositiveBack (b : Bounds p m) (X : ℝ → Fin p → ℝ) (Y : ℝ → Fin m → ℝ) : Prop where
  initial : X 0 = 1
  slow_nn : ∀ t ≥ 0, 0 ≤ X t
  fast_nn : ∀ t ≥ 0, 0 ≤ Y t
  slow : ∀ t ≥ 0, HasDerivAt X (b.A *ᵥ X t + b.U *ᵥ Y t) t
  fast : ∀ t ≥ 0, HasDerivAt Y (b.loss.D *ᵥ Y t - b.V *ᵥ X t) t

theorem PositiveBack.monotone (h : b.PositiveBack X Y) (hb : b.Valid) :
    MonotoneOn X (Ici 0) := by
  intro t ht s hs he a
  exact mono_of_deriv (convex_Ici 0) (g := fun r => X r a)
    (g' := fun r => (b.A *ᵥ X r + b.U *ᵥ Y r) a)
    (fun r hr => hasDerivAt_pi.mp (h.slow _ hr) a)
    (fun r hr => add_nonneg (mulVec_nonneg hb.2.1 (h.slow_nn _ hr) a)
      (mulVec_nonneg hb.2.2.2.1 (h.fast_nn _ hr) a)) ht hs he

theorem PositiveBack.iter_le (h : b.PositiveBack X Y) (hb : b.Valid) (n : ℕ) :
    ∀ t ≥ 0, b.iter n *ᵥ X t ≤ Y t := by
  induction n with
  | zero => simpa only [iter,zero_mulVec] using h.fast_nn
  | succ n ih =>
    intro t ht
    let S := b.iter n
    let R := b.step S - S
    have hR : Nonneg R := fun i a => sub_nonneg.mpr (hb.iter_mono i a (Nat.le_succ n))
    suffices hle : R *ᵥ X t ≤ Y t - S *ᵥ X t by
      rw [show R = b.step S - S from rfl,sub_mulVec,sub_le_sub_iff_right] at hle
      exact hle
    intro i
    let g := fun s => Y s i - (S *ᵥ X s) i
    let dg := fun s => (b.loss.D *ᵥ Y s - b.V *ᵥ X s - S *ᵥ (b.A *ᵥ X s + b.U *ᵥ Y s)) i
    refine lower_on_ray (g := g) (g' := dg) b.cap_pos ?_ ?_ ?_
    · intro s hs
      exact (hasDerivAt_pi.mp (h.fast _ (ht.trans hs)) i).fun_sub
        (mulVec_deriv (hasDerivAt_pi.mp (h.slow _ (ht.trans hs))) S i)
    · exact fun s hs => sub_nonneg.mpr (ih s (ht.trans hs) i)
    · intro s hs
      apply (hb.step_bound (hb.iter_nn n) (ih s (ht.trans hs)) i).trans
      apply mul_le_mul_of_nonneg_left _ b.cap_pos.le
      have hinc := mulVec_mono hR (h.monotone hb ht (ht.trans hs) hs) i
      simp only [R,sub_mulVec,Pi.sub_apply] at hinc
      change Y s i - (b.step S *ᵥ X s) i ≤ Y s i - (S *ᵥ X s) i - _
      simp only [R,sub_mulVec,Pi.sub_apply]
      linarith only [hinc]

theorem PositiveBack.bounded (h : b.PositiveBack X Y) (hb : b.Valid) : b.IterBounded := by
  intro i a
  refine ⟨Y 0 i,?_⟩
  rintro _ ⟨n,rfl⟩
  have he := h.iter_le hb n 0 le_rfl i
  rw [h.initial,mulVec,dotProduct] at he
  simp only [Pi.one_apply,mul_one] at he
  exact (Finset.single_le_sum (f := fun a => b.iter n i a)
    (fun a _ => hb.iter_nn _ i a) (Finset.mem_univ a)).trans he

theorem PositiveBack.least_le (h : b.PositiveBack X Y) (hb : b.Valid) :
    b.least *ᵥ 1 ≤ Y 0 := by
  intro i
  have hl : Tendsto (fun n => (b.iter n *ᵥ X 0) i) atTop (𝓝 ((b.least *ᵥ X 0) i)) :=
    tendsto_finsetSum Finset.univ fun a _ => ((h.bounded hb).entry hb i a).mul_const (X 0 a)
  rw [← h.initial]
  exact le_of_tendsto hl (Eventually.of_forall fun n => h.iter_le hb n _ le_rfl i)

end Bounds

end DirectedFastSlow

end
