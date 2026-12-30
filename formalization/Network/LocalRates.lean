module

public import Network.LocalEigen

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! The two diagonal Perron vectors lift to genuine nullvectors of the
component pencil, one on the right and one on the left. -/

namespace Bounds

variable {p m : ℕ} {b : Bounds p m} {v : Vertex p m}
  {S : Matrix (Fin m) (Fin p) ℝ} {y : ℝ}

def splitRate (b : Bounds p m) (y : ℝ) : Vertex p m → ℝ :=
  Sum.elim (fun _ => y) (fun _ => b.cap - y)

theorem pencil_K (b : Bounds p m) (y : ℝ) : b.pencil y = b.K - diagonal (b.splitRate y) := by
  rw [pencil,K_eq]
  ext i j
  by_cases h : i = j
  · subst j
    cases i <;> simp [splitRate] <;> ring
  · simp [h]

theorem Riccati.col_kernel (hs : b.Riccati S) (hb : b.Valid) (hc : b.Causal S)
    {x : Fin p → ℝ} (hx : b.OnComp v Sum.inl x) (he : b.cutT v S x = y • x)
    (j) (hj : j ∈ b.scc v) :
    (b.K *ᵥ col S x) j = b.splitRate y j * col S x j := by
  have hslow (a) (ha : Sum.inl a ∈ b.scc v) : (b.T S *ᵥ x) a = (y • x) a := by
    simpa only [cutT,ite_eq_left ha] using congrFun he a
  cases j with
  | inl a =>
    rw [K_slow]
    exact hslow a hj
  | inr i =>
    have h₁ := hc.right_eq ((hb.follows_T hc).down hx.down) (hx.smul y).down hslow hj
    have h₂ := b.K_col S x i
    rw [h₁,mulVec_smul,Pi.smul_apply,smul_eq_mul,hs.fixed] at h₂
    change _ = (b.cap-y) * (S *ᵥ x) i
    linarith only [h₂]

theorem Riccati.row_kernel (hs : b.Riccati S) (hb : b.Valid) (hc : b.Causal S)
    {z : Fin m → ℝ} (hz : b.OnComp v Sum.inr z) (he : b.cutQ v S z = (b.cap-y) • z)
    (j) (hj : j ∈ b.scc v) :
    (row S z ᵥ* b.K) j = b.splitRate y j * row S z j := by
  have hfast (i) (hi : Sum.inr i ∈ b.scc v) : (z ᵥ* b.Q S) i = ((b.cap-y) • z) i := by
    simpa only [cutQ,ite_eq_left hi] using congrFun he i
  cases j with
  | inr i =>
    rw [K_fast]
    exact hfast i hj
  | inl a =>
    have h₁ := hc.left_eq ((hb.follows_Q hc).up hz.up) (hz.smul (b.cap-y)).up hfast hj
    have h₂ := b.K_row S z a
    rw [h₁,smul_vecMul,Pi.smul_apply,smul_eq_mul,hs.fixed] at h₂
    change _ = y * (z ᵥ* S) a
    linarith only [h₂]

theorem Valid.root_rate [NeZero m] (hb : b.Valid) (h : sa (b.W v y) = 0) :
    y ∈ b.rates v := by
  refine hb.rate_iff.mpr ⟨h.le,fun hs => ?_⟩
  rw [W_fast hs,(hb.W_metzler _ _).shift_sa] at h
  linarith only [h,hb.W_fast_stable hs]

theorem cut_mem (x : Vertex p m → ℝ) (j) (hj : j ∈ b.scc v) :
    extendZero (fun k : b.scc v => x k.val) j = x j := extendZero_mem _ hj

theorem cut_on (b : Bounds p m) (v : Vertex p m) (x : Vertex p m → ℝ) :
    b.OnComp v id (extendZero (fun k : b.scc v => x k.val)) :=
  fun _ h => by_contra fun hj => h (extendZero_out _ hj)

theorem Valid.kernel_right (hb : b.Valid) {x : Vertex p m → ℝ}
    (hx : b.Down v id x)
    (he : ∀ j ∈ b.scc v, (b.K *ᵥ x) j = b.splitRate y j * x j) :
    b.W v y *ᵥ (fun j => x j.val) = 0 := by
  funext j
  rw [W_pencil,← extendZero_mulVec,pencil_K,sub_mulVec,Pi.sub_apply,mulVec_diagonal,
    hb.follows_K.right_eq (b.cut_on v x).down hx (cut_mem x) j.property,
    cut_mem _ _ j.property,he _ j.property,sub_self]
  rfl

theorem Valid.kernel_left (hb : b.Valid) {x : Vertex p m → ℝ}
    (hx : b.Up v id x)
    (he : ∀ j ∈ b.scc v, (x ᵥ* b.K) j = b.splitRate y j * x j) :
    (fun j : b.scc v => x j.val) ᵥ* b.W v y = 0 := by
  funext j
  rw [W_pencil,← extendZero_vecMul,pencil_K,vecMul_sub,Pi.sub_apply,vecMul_diagonal,
    hb.follows_K.left_eq (b.cut_on v x).up hx (cut_mem x) j.property,
    cut_mem _ _ j.property,he _ j.property,mul_comm,sub_self]
  rfl

end Bounds

end DirectedFastSlow

end
