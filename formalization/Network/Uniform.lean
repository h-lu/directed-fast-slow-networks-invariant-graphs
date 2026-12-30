module

public import Network.Profiles
public import Network.Forward

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Coordinates for the two systems of witnesses.
The number of coordinates at a fast vertex is either one or two. -/

open scoped ContDiff

variable {p m : ℕ} {n : Dims p m}

theorem ray_deriv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u v : V) : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add u)

theorem ray_fderiv {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {g : V → W} {u : V}
    (hg : DifferentiableAt ℝ g u) (v : V) :
    HasDerivAt (fun t : ℝ => g (u + t • v)) (fderiv ℝ g u v) 0 := by
  apply HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => u + t • v) (l := g)
    (l' := fderiv ℝ g u) _ _ (ray_deriv u v)
  simpa using hg.hasFDerivAt

theorem ray_Fx {f : Field n} {y : State n} (h : DifferentiableAt ℝ (lifted f) y)
    (a c) (v : E (n.k c)) :
    HasDerivAt (fun t : ℝ => (lifted f (y + t • (Pi.single c v,0))).1 a) (Fx f y a c v) 0 := by
  have hd := differentiableAt_pi.mp h.fst a
  unfold Fx
  rw [partial_slow hd]
  exact ray_fderiv hd _

theorem ray_Fz {f : Field n} {y : State n} (h : DifferentiableAt ℝ (lifted f) y)
    (a i) (v : E (n.q i)) :
    HasDerivAt (fun t : ℝ => (lifted f (y + t • (0,Pi.single i v))).1 a) (Fz f y a i v) 0 := by
  have hd := differentiableAt_pi.mp h.fst a
  unfold Fz
  rw [partial_fast hd]
  exact ray_fderiv hd _

theorem ray_Gx {f : Field n} {y : State n} (h : DifferentiableAt ℝ (lifted f) y)
    (i a) (v : E (n.k a)) :
    HasDerivAt (fun t : ℝ => (lifted f (y + t • (Pi.single a v,0))).2 i) (Gx f y i a v) 0 := by
  have hd := differentiableAt_pi.mp h.snd i
  unfold Gx
  rw [partial_slow hd]
  exact ray_fderiv hd _

theorem ray_Gz {f : Field n} {y : State n} (h : DifferentiableAt ℝ (lifted f) y)
    (i j) (v : E (n.q j)) :
    HasDerivAt (fun t : ℝ => (lifted f (y + t • (0,Pi.single j v))).2 i) (Gz f y i j v) 0 := by
  have hd := differentiableAt_pi.mp h.snd i
  unfold Gz
  rw [partial_fast hd]
  exact ray_fderiv hd _

namespace Example

abbrev uniform (p m q : ℕ) [NeZero q] : Dims p m :=
  ⟨fun _ => 1, fun _ => q, fun _ => Nat.zero_lt_one, fun _ => NeZero.pos _⟩

variable {q : ℕ} [NeZero q]

def pack (a : ℝ) : E 1 := WithLp.toLp 2 fun _ => a

@[simp] theorem pack_get (a : ℝ) (j : Fin 1) : pack a j = a := rfl

@[simp] theorem get_pack (v : E 1) : pack (v 0) = v := by
  ext j
  exact congrArg v.ofLp (Subsingleton.elim _ _)

@[simp] theorem pack_zero : pack 0 = 0 := by ext; rfl

@[simp] theorem norm_one (x : E 1) : ‖x‖ = |x 0| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

@[simp] theorem inner_one (x y : E 1) : ⟪x,y⟫_ℝ = x 0 * y 0 := by
  simp [PiLp.inner_apply, mul_comm]

omit [NeZero q] in
theorem get_deriv
    {x : ℝ → E q} {v : E q} {t : ℝ} (h : HasDerivAt x v t) (j : Fin q) :
    HasDerivAt (fun s => x s j) (v j) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t h

def slowVal (x : Lift (uniform p m q)) (a : Fin p) : ℝ := x a 0
def fastVal (j : Fin q) (z : Fast (uniform p m q)) (i : Fin m) : ℝ := z i j

def ofSlow (m q : ℕ) [NeZero q] (x : Fin p → ℝ) : Lift (uniform p m q) := fun a => pack (x a)

@[simp] theorem slowVal_ofSlow (x : Fin p → ℝ) :
    slowVal (ofSlow m q x) = x := rfl

theorem slowVal_injective : Function.Injective (slowVal (p := p) (m := m) (q := q)) := by
  intro x y h
  funext a
  exact (get_pack (x a)).symm.trans ((congrArg pack (congrFun h a)).trans (get_pack (y a)))

@[simp] theorem slowVal_zero : slowVal (0 : Lift (uniform p m q)) = 0 := rfl
@[simp] theorem fastVal_zero (j : Fin q) : fastVal j (0 : Fast (uniform p m q)) = 0 := rfl

theorem cont_slowVal : ContDiff ℝ ω (slowVal (p := p) (m := m) (q := q)) := by
  refine contDiff_pi.mpr fun a => ?_
  exact (contDiff_piLp_apply 2).comp (contDiff_apply ℝ _ a)

theorem cont_fastVal (j : Fin q) : ContDiff ℝ ω (fastVal (p := p) (m := m) j) := by
  refine contDiff_pi.mpr fun i => ?_
  exact (contDiff_piLp_apply 2).comp (contDiff_apply ℝ _ i)

theorem cont_ofSlow (m q : ℕ) [NeZero q] : ContDiff ℝ ω (ofSlow (p := p) m q) :=
  contDiff_pi.mpr fun a => (contDiff_piLp 2).mpr fun _ => contDiff_apply ℝ _ a

theorem slow_deriv {x : ℝ → State (uniform p m q)} {v : State (uniform p m q)} {t}
    (h : HasDerivAt x v t) (a) :
    HasDerivAt (fun s => slowVal (x s).1 a) (slowVal v.1 a) t :=
  get_deriv (slow_row_deriv h a) 0

theorem fast_deriv {x : ℝ → State (uniform p m q)} {v : State (uniform p m q)} {t}
    (h : HasDerivAt x v t) (j : Fin q) (i) :
    HasDerivAt (fun s => fastVal j (x s).2 i) (fastVal j v.2 i) t :=
  get_deriv (fast_row_deriv h i) j

end Example

end DirectedFastSlow

end
