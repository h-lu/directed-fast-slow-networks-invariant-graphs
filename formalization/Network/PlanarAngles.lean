module

public import Network.PlanarBounds
public import Network.Driven

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Uniformly small angles for the sign argument. -/

namespace Example

variable {p m : ℕ} {d : Data p m} {σ b θ : ℝ}

def direct (b θ : ℝ) := b * Real.cos (θ / b)
def skew (b θ : ℝ) := if b = 0 then θ else b * Real.sin (θ / b)

theorem spin_fst (b θ : ℝ) (z : E 2) :
    spin b θ z 0 = direct b θ * z 0 - skew b θ * z 1 := by
  by_cases h : b = 0 <;> simp [spin,direct,skew,h]
  ring

theorem spin_snd (b θ : ℝ) (z : E 2) :
    spin b θ z 1 = direct b θ * z 1 + skew b θ * z 0 := by
  by_cases h : b = 0 <;> simp [spin,direct,skew,h]
  ring

theorem direct_range (hb : 0 ≤ b) (hθ : |θ / b| ≤ Real.pi / 3) :
    b / 2 ≤ direct b θ ∧ direct b θ ≤ b := by
  unfold direct
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (by linarith only [Real.pi_pos]) hθ
  rw [Real.cos_abs,Real.cos_pi_div_three] at h
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left h hb],
    mul_le_of_le_one_right hb (Real.cos_le_one _)⟩

theorem skew_nn (hb : 0 ≤ b) (ht : 0 ≤ θ) (hθ : |θ / b| ≤ Real.pi / 3) :
    0 ≤ skew b θ := by
  by_cases h : b = 0
  · simpa [skew,h]
  · rw [skew,ite_eq_right h]
    exact mul_nonneg hb (Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg ht hb)
      ((le_abs_self _).trans (hθ.trans (by linarith only [Real.pi_pos]))))

theorem skew_abs (b θ : ℝ) : |skew b θ| ≤ |θ| := by
  by_cases h : b = 0
  · simp [skew,h]
  rw [skew,ite_eq_right h,abs_mul]
  apply (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg b)).trans
  rw [← abs_mul,mul_div_cancel₀ _ h]

theorem phaseSum_abs (hs : 0 < σ) {c : Fin p → ℝ} (hc : 0 ≤ c) (x) :
    |phaseSum σ c x| ≤ (∑ a, c a) * σ := by
  rw [phaseSum,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul,abs_of_nonneg (hc a)]
  exact mul_le_mul_of_nonneg_left (phi_abs hs _) (hc a)

theorem phaseSum_nn (hs : 0 < σ) {c x : Fin p → ℝ} (hc : 0 ≤ c) (hx : Sector x) :
    0 ≤ phaseSum σ c x :=
  Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (phi_nonneg hs (hx a).1 (hx a).2)

structure PlaneSize (d : Data p m) (σ : ℝ) : Prop where
  small : Small d σ
  edges : ∀ i j, mass d i j * σ / d.loss.B i j ≤ Real.pi / 3
  force : ∀ i, (∑ a, d.u i a) * σ / d.f i ≤ Real.pi / 3
  margin : ∀ i, (∑ j, mass d i j * σ * d.radii j) ≤ d.ε * (d.f i / 2)

theorem plane_size_exists (hd : d.Valid) : ∃ σ, PlaneSize d σ := by
  have h (c b : ℝ) : ∀ᶠ σ in 𝓝[>] 0, c * σ / b ≤ Real.pi / 3 := by
    have hc : Continuous (fun σ => c * σ / b) := by fun_prop
    exact hc.continuousWithinAt.tendsto.eventually
      (ge_mem_nhds (by simpa using (show 0 < Real.pi / 3 by positivity)))
  have h₁ : ∀ᶠ σ in 𝓝[>] 0, ∀ i j, mass d i j * σ / d.loss.B i j ≤ Real.pi / 3 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => h _ _
  have h₂ : ∀ᶠ σ in 𝓝[>] 0, ∀ i, (∑ a, d.u i a) * σ / d.f i ≤ Real.pi / 3 :=
    eventually_all.mpr fun i => h _ _
  have h₃ : ∀ᶠ σ in 𝓝[>] 0, ∀ i, (∑ j, mass d i j * σ * d.radii j) ≤ d.ε * (d.f i / 2) := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun σ => ∑ j, mass d i j * σ * d.radii j) := by fun_prop
    exact hc.continuousWithinAt.tendsto.eventually
      (ge_mem_nhds (by simpa using mul_pos hd.2.1 (half_pos (hd.2.2.1 i))))
  obtain ⟨σ,hs,he,hf,hm⟩ := ((eventually_small hd).and (h₁.and (h₂.and h₃))).exists
  exact ⟨σ,hs,he,hf,hm⟩

theorem edge_nn (hd : d.Valid) (i j) : 0 ≤ edge d i j := fun a => hd.2.2.2.2.2.2.2.1 a i j
theorem force_nn (hd : d.Valid) (i) : 0 ≤ d.u i := hd.2.2.2.2.2.2.1 i

theorem PlaneSize.edge_angle (hs : PlaneSize d σ) (hd : d.Valid) (x i j) :
    |phaseSum σ (edge d i j) x / d.loss.B i j| ≤ Real.pi / 3 := by
  rw [abs_div,abs_of_nonneg (hd.1.2.1 i j)]
  exact (div_le_div_of_nonneg_right (phaseSum_abs hs.small.1 (edge_nn hd i j) x)
    (hd.1.2.1 i j)).trans (hs.edges i j)

theorem PlaneSize.force_angle (hs : PlaneSize d σ) (hd : d.Valid) (x i) :
    |phaseSum σ (d.u i) x / d.f i| ≤ Real.pi / 3 := by
  rw [abs_div,abs_of_pos (hd.2.2.1 i)]
  exact (div_le_div_of_nonneg_right (phaseSum_abs hs.small.1 (force_nn hd i) x)
    (hd.2.2.1 i).le).trans (hs.force i)

def along (d : Data p m) (σ : ℝ) (x : Fin p → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => direct (d.loss.B i j) (phaseSum σ (edge d i j) x)

theorem PlaneSize.along_range (hs : PlaneSize d σ) (hd : d.Valid) (x i j) :
    0 ≤ along d σ x i j ∧ along d σ x i j ≤ d.loss.B i j := by
  have h := direct_range (hd.1.2.1 i j) (hs.edge_angle hd x i j)
  exact ⟨(div_nonneg (hd.1.2.1 i j) zero_le_two).trans h.1, h.2⟩

end Example

end DirectedFastSlow

end
