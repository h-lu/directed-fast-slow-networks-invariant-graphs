module

public import Network.Drive
public import Network.Cone
public import Network.Arrival

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Sign and monotonicity for the slow components of the analytic examples. -/

namespace Example

theorem constant_at_zero {g g' : ℝ → ℝ} {K : ℝ}
    (hd : ∀ t, HasDerivAt g (g' t) t) (hb : ∀ t, |g' t| ≤ K * |g t|)
    {s : ℝ} (h0 : g s = 0) (t : ℝ) : g t = 0 := by
  let u := fun t => g t ^ 2
  let v := fun t => 2 * g t * g' t
  have hv (t) (_ : t ∈ (univ : Set ℝ)) : HasDerivAt u (v t) t := by
    simpa [u,v,Pi.pow_def] using (hd t).pow 2
  have ha (t) : |v t| ≤ 2 * K * u t := by
    simp only [v,u,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    calc
      _ ≤ 2 * |g t| * (K * |g t|) := mul_le_mul_of_nonneg_left (hb _) (by positivity)
      _ = _ := by rw [show 2 * |g t| * (K * |g t|) = 2 * K * |g t| ^ 2 by ring, sq_abs]
  have hz : u s = 0 := by simp [u,h0]
  have hu : u t ≤ 0 := by
    rcases le_total t s with h|h
    · have h1 := factor_mono convex_univ hv (a := 2*K) (fun r _ => by
        linarith only [(abs_le.mp (ha r)).1]) (mem_univ t) (mem_univ s) h
      simp only [hz,mul_zero] at h1
      exact nonpos_of_mul_nonpos_right h1 (Real.exp_pos _)
    · have h1 := factor_anti convex_univ hv (a := -(2*K)) (fun r _ => by
        linarith only [(abs_le.mp (ha r)).2]) (mem_univ s) (mem_univ t) h
      simp only [hz,mul_zero] at h1
      exact nonpos_of_mul_nonpos_right h1 (Real.exp_pos _)
  exact sq_eq_zero_iff.mp (hu.antisymm (sq_nonneg _))

variable {p m : ℕ} {d : Data p m} {σ : ℝ} {I : Set (Fin p)}
  {x : ℝ → Fin p → ℝ} {Y : ℝ → Fin m → ℝ} {u : Fin p → ℝ}

def Driven (d : Data p m) (σ : ℝ) (I : Set (Fin p)) (x : ℝ → Fin p → ℝ)
    (Y : ℝ → Fin m → ℝ) : Prop :=
  ∀ t a, HasDerivAt (fun s => x s a) (d.ε * drive d σ I (x t) (Y t) a) t

def corner (I : Set (Fin p)) (u : Fin p → ℝ) (a : Fin p) :=
  if a ∈ I then topPhase - Real.pi/4 * u a else 0

theorem drive_upper (hd : d.Valid) (hs : Small d σ) (x : Fin p → ℝ)
    (Y : Fin m → ℝ) (a : Fin p) :
    |drive d σ I x Y a| ≤ 2 * d.L a a * |x a - topPhase| := by
  have hL := hd.2.2.2.2.1 a
  by_cases ha : a ∈ I
  · rw [drive,ite_eq_left ha,abs_neg]
    have hcos : |Real.cos (x a)| ≤ |x a - topPhase| := by
      simpa [topPhase] using Real.abs_cos_sub_cos_le (x a) topPhase
    have hH : |H (x a)| ≤ |x a - topPhase| := by
      rw [H,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans hcos
    have hg : |gate (x a)| ≤ 2 * |x a - topPhase| := by
      rw [abs_of_nonneg (gate_bounds _).1, gate]
      calc
        _ = (1 + Real.sin (x a)^2) * Real.cos (x a)^2 := by
          rw [Real.cos_sq']; ring
        _ ≤ 2 * (|Real.cos (x a)| * |Real.cos (x a)|) := by
          rw [← sq,sq_abs]
          exact mul_le_mul_of_nonneg_right (by linarith [Real.sin_sq_le_one (x a)]) (sq_nonneg _)
        _ ≤ _ := by
          gcongr
          exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hcos
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hL]
    linarith only [mul_le_mul_of_nonneg_left hH hL.le,
      mul_le_mul hg (input_abs hd hs x Y a) (abs_nonneg _) (by positivity)]
  · rw [drive,ite_eq_right ha,abs_zero]
    positivity

theorem Driven.top (hx : Driven d σ I x Y) (hd : d.Valid) (hs : Small d σ)
    {a : Fin p} {s : ℝ} (he : x s a = topPhase) (t) : x t a = topPhase := by
  apply sub_eq_zero.mp
  refine constant_at_zero (g := fun r => x r a - topPhase) (K := d.ε * (2 * d.L a a))
    (fun r => (hx r a).sub_const _) (fun r => ?_) (sub_eq_zero.mpr he) t
  rw [abs_mul,abs_of_pos hd.2.1,mul_assoc]
  exact mul_le_mul_of_nonneg_left (drive_upper hd hs _ _ _) hd.2.1.le

theorem Driven.upper (hx : Driven d σ I x Y) (hd : d.Valid) (hs : Small d σ)
    (hu : u ∈ box (Fin p)) (h0 : x 0 = corner I u) (t a) : x t a ≤ topPhase := by
  have hinit : x 0 a ≤ topPhase := by
    rw [h0,corner]
    split
    · exact sub_le_self _ (mul_nonneg (by positivity) ((mem_box.mp hu a).1))
    · exact topPhase_pos.le
  by_contra! h
  obtain ⟨s,he⟩ := intermediate_value_univ 0 t
    (show Continuous fun r => x r a from continuous_iff_continuousAt.mpr
      (fun r => (hx r a).continuousAt)) (show topPhase ∈ Icc (x 0 a) (x t a) from ⟨hinit,h.le⟩)
  exact h.ne (hx.top hd hs he t).symm

theorem Driven.inactive (hx : Driven d σ I x Y) (h0 : x 0 = corner I u)
    {a : Fin p} (ha : a ∉ I) (t) : x t a = 0 := by
  exact constant_at_zero (g := fun r => x r a) (K := 0) (fun r => hx r a)
    (by simp [drive,ha]) (s := 0) (by simp [h0,corner,ha]) t

theorem drive_quarter (hd : d.Valid) (hs : Small d σ) {x : Fin p → ℝ}
    (Y : Fin m → ℝ) {a : Fin p} (ha : a ∈ I) (hx : x a = Real.pi/4) :
    drive d σ I x Y a < 0 := by
  have h : (Real.sqrt 2 / 2)^2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [drive,ite_eq_left ha,H,gate,hx,Real.sin_pi_div_four,Real.cos_pi_div_four,
    ← sq, show (Real.sqrt 2 / 2)^4 = ((Real.sqrt 2 / 2)^2)^2 by ring,h]
  linarith only [hd.2.2.2.2.1 a,(abs_le.mp (input_abs hd hs x Y a)).1]

theorem Driven.before (hx : Driven d σ I x Y) (hd : d.Valid) (hs : Small d σ)
    (hu : u ∈ box (Fin p)) (h0 : x 0 = corner I u) {t : ℝ} (ht : t ≤ 0)
    {a : Fin p} (ha : a ∈ I) : Real.pi/4 ≤ x t a := by
  let g := fun t => Real.pi/4 - x (-t) a
  let g' := fun t => d.ε * drive d σ I (x (-t)) (Y (-t)) a
  have hg (s) (_ : s ∈ Icc 0 (-t)) : HasDerivAt g (g' s) s := by
    convert (((hx (-s) a).comp s (hasDerivAt_id' s).neg).const_sub (Real.pi/4)) using 1
    · rfl
    · unfold g'
      ring
  have hinit : g 0 ≤ 0 := by
    simp only [g,neg_zero,h0,corner,ite_eq_left ha,topPhase]
    linarith only [mul_le_mul_of_nonneg_left (mem_box.mp hu a).2 Real.pi_pos.le]
  have hneg (s) (_ : s ∈ Icc 0 (-t)) (he : g s = 0) : g' s < 0 :=
    mul_neg_of_pos_of_neg hd.2.1
      (drive_quarter hd hs _ ha (sub_eq_zero.mp he).symm)
  simpa [g] using start_barrier hg hinit hneg (-t) (right_mem_Icc.mpr (neg_nonneg.mpr ht))

def Sector (x : Fin p → ℝ) : Prop := ∀ a, 0 ≤ x a ∧ x a ≤ topPhase

def PastSign (x : ℝ → Fin p → ℝ) (Y : ℝ → Fin m → ℝ) : Prop :=
  ∀ T : ℝ, (∀ t ≤ T, Sector (x t)) → 0 ≤ Y T

theorem input_nn (hd : d.Valid) (hs : 0 < σ) {x : Fin p → ℝ} {Y : Fin m → ℝ}
    (hx : Sector x) (hY : 0 ≤ Y) (a) : 0 ≤ input d σ x Y a :=
  add_nonneg (Finset.sum_nonneg fun c _ =>
    mul_nonneg (offL_nn hd a c) (phi_nonneg hs (hx c).1 (hx c).2))
    (Finset.sum_nonneg fun i _ => mul_nonneg (hd.2.2.2.2.2.1 a i) (sat_nonneg hs (hY i)))

theorem drive_le (hd : d.Valid) (hs : 0 < σ) {x : Fin p → ℝ} {Y : Fin m → ℝ}
    (hx : Sector x) (hY : 0 ≤ Y) {a} (ha : a ∈ I) :
    drive d σ I x Y a ≤ -(d.L a a * H (x a)) := by
  rw [drive,ite_eq_left ha]
  exact neg_le_neg (le_add_of_nonneg_right (mul_nonneg (gate_bounds _).1 (input_nn hd hs hx hY a)))

theorem Driven.sector (hx : Driven d σ I x Y) (hd : d.Valid) (hs : Small d σ)
    (hu : u ∈ box (Fin p)) (h0 : x 0 = corner I u) {T : ℝ}
    (h : ∀ s ∈ Icc 0 T, ∀ a ∈ I, 0 ≤ x s a) : ∀ s ≤ T, Sector (x s) := by
  intro s hs' a
  refine ⟨?_,hx.upper hd hs hu h0 s a⟩
  by_cases ha : a ∈ I
  · rcases le_total 0 s with ht|ht
    · exact h s ⟨ht,hs'⟩ a ha
    · exact le_trans (by positivity) (hx.before hd hs hu h0 ht ha)
  · exact (hx.inactive h0 ha s).symm.le

theorem Driven.decreasing (hx : Driven d σ I x Y) (hd : d.Valid) (hs : Small d σ)
    (hp : PastSign x Y) {T : ℝ} (h : ∀ s ≤ T, Sector (x s)) (a) :
    AntitoneOn (fun t => x t a) (Iic T) := by
  refine anti_of_deriv (convex_Iic _) (fun t _ => hx t a) fun t ht => ?_
  apply mul_nonpos_of_nonneg_of_nonpos hd.2.1.le
  by_cases ha : a ∈ I
  · exact (drive_le hd hs.1 (h t ht) (hp t fun s hst => h s (hst.trans ht)) ha).trans
      (neg_nonpos.mpr (mul_nonneg (hd.2.2.2.2.1 a).le (H_nonneg (h t ht a).1 (h t ht a).2)))
  · simp [drive,ha]

end Example

end DirectedFastSlow

end
