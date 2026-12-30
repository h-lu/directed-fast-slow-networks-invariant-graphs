module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Invariant graphs in finite directed fast–slow networks

Candidate statements of Theorems 1.3 and 1.4 in Haibo Lu, *Invariant graphs, sharp
regularity and first passage in directed fast–slow networks*, pp. 6–7. The two
proof holes are deliberate placeholders awaiting independent review and later proofs.

Block numbers start at zero here. Matrices act on columns. The norm of a finite
real column is the maximum norm. Inside each block the norm is Euclidean.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

variable {p m : ℕ}

/-! ## Fixed numerical data (1.1)–(1.4), (1.7) -/

/-- Spectral abscissa, the largest real part in the complex spectrum.
All uses have a finite nonempty index type. -/
def sa {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) : ℝ :=
  sSup (Complex.re '' spectrum ℂ (M.map Complex.ofReal))

/-- Spectral radius of a nonempty finite real matrix, using all complex eigenvalues. -/
def rho {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) : ℝ :=
  sSup ((fun z : ℂ => ‖z‖) '' spectrum ℂ (M.map Complex.ofReal))

/-- Entrywise nonnegativity, including on rectangular matrices. -/
def Nonneg {ι κ : Type} (M : Matrix ι κ ℝ) : Prop := ∀ i j, 0 ≤ M i j

/-- Fast losses and possible fast-to-fast transmissions. -/
structure Loss (m : ℕ) where
  γ : Fin m → ℝ
  B : Matrix (Fin m) (Fin m) ℝ

/-- The matrix Γ − B from (1.2). -/
def Loss.D (l : Loss m) : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal l.γ - l.B

/-- Positive losses, nonnegative transmissions with zero diagonal, and d > 0. -/
def Loss.Contracting (l : Loss m) : Prop :=
  (∀ i, 0 < l.γ i) ∧ Nonneg l.B ∧ (∀ i, l.B i i = 0) ∧ 0 < -sa (-l.D)

/-- The fixed bounds of Definition 1.1. Block dimensions and vector fields vary separately. -/
structure Data (p m : ℕ) where
  loss : Loss m
  ε : ℝ
  f : Fin m → ℝ
  L : Matrix (Fin p) (Fin p) ℝ
  P : Matrix (Fin p) (Fin m) ℝ
  u : Matrix (Fin m) (Fin p) ℝ
  C : Fin p → Matrix (Fin m) (Fin m) ℝ

/-- All sign and support conditions of §1.1. Each C may have diagonal entries. -/
def Data.Valid (d : Data p m) : Prop :=
  d.loss.Contracting ∧ 0 < d.ε ∧ (∀ i, 0 < d.f i) ∧
  Nonneg d.L ∧ (∀ a, 0 < d.L a a) ∧ Nonneg d.P ∧ Nonneg d.u ∧ (∀ a, Nonneg (d.C a)) ∧
  ∀ a i j, i ≠ j → d.loss.B i j = 0 → d.C a i j = 0

/-- Full-network response computed before any component restriction. -/
def Data.h (d : Data p m) : Fin m → ℝ := d.loss.D⁻¹ *ᵥ d.f

/-- Radii of the prescribed product. -/
def Data.radii (d : Data p m) : Fin m → ℝ := d.ε • d.h

/-- Displacement-dependent slow-to-fast derivative bound at block lengths w. -/
def Data.gain (d : Data p m) (w : Fin m → ℝ) (i : Fin m) (a : Fin p) : ℝ :=
  d.ε * d.u i a + (d.C a *ᵥ w) i

/-- The unscaled envelope K from (1.7). -/
def Data.K (d : Data p m) : Matrix (Fin m) (Fin p) ℝ :=
  Matrix.of fun i a => d.u i a + (d.C a *ᵥ d.h) i

/-- Fast-time derivative bounds. They can also be given directly on an invariant product. -/
structure Bounds (p m : ℕ) where
  loss : Loss m
  A : Matrix (Fin p) (Fin p) ℝ
  U : Matrix (Fin p) (Fin m) ℝ
  V : Matrix (Fin m) (Fin p) ℝ

/-- Hypotheses on directly given derivative bounds (§1.2). -/
def Bounds.Valid (b : Bounds p m) : Prop :=
  b.loss.Contracting ∧ Nonneg b.A ∧ (∀ a, 0 < b.A a a) ∧ Nonneg b.U ∧ Nonneg b.V

/-- The particular fast-time bounds induced by Definition 1.1. -/
def Data.bounds (d : Data p m) : Bounds p m :=
  ⟨d.loss, d.ε • d.L, d.ε • d.P, d.ε • d.K⟩

/-! ## Definition 1.2 and the two tests -/

/-- Slow vertices are on the left, fast vertices on the right. -/
abbrev Vertex (p m : ℕ) := Fin p ⊕ Fin m

namespace Bounds

/-- Matrix of possible influences. The column is the sender. -/
def influence (b : Bounds p m) : Matrix (Vertex p m) (Vertex p m) ℝ :=
  Matrix.fromBlocks b.A b.U b.V b.loss.B

/-- Directed reachability, allowing zero steps. -/
def Reaches (b : Bounds p m) : Vertex p m → Vertex p m → Prop :=
  Relation.ReflTransGen (fun v w => 0 < b.influence w v)

/-- The strongly connected component represented by v. -/
def scc (b : Bounds p m) (v : Vertex p m) : Set (Vertex p m) :=
  {w | b.Reaches v w ∧ b.Reaches w v}

/-- Membership of some slow vertex in the component. -/
def HasSlow (b : Bounds p m) (v : Vertex p m) : Prop :=
  ∃ a, Sum.inl a ∈ b.scc v

/-- Membership of some fast vertex in the component. -/
def HasFast (b : Bounds p m) (v : Vertex p m) : Prop :=
  ∃ i, Sum.inr i ∈ b.scc v

/-- Presence of both types in a single component. -/
def Mixed (b : Bounds p m) (v : Vertex p m) : Prop := b.HasSlow v ∧ b.HasFast v

/-- Principal restriction of the pencil (1.8) to the actual component. -/
def W (b : Bounds p m) (v : Vertex p m) (y : ℝ) : Matrix (b.scc v) (b.scc v) ℝ :=
  (Matrix.fromBlocks (b.A - y • 1) b.U b.V (-b.loss.D + y • 1)).submatrix
    Subtype.val Subtype.val

/-- The rate set. On a pure component W(0) is respectively Aⱼ or −Dⱼ.
On a mixed component the non-strict test retains a possible singleton. -/
def rates (b : Bounds p m) (v : Vertex p m) : Set ℝ :=
  if b.Mixed v then {y | sa (b.W v y) ≤ 0}
  else if b.HasSlow v then Ici (rho (b.W v 0))
  else Icc 0 (-sa (b.W v 0))

/-- Test (1.10). Each mixed component has its own admissible rate. -/
def Passes (b : Bounds p m) : Prop :=
  ∀ v, b.Mixed v → (b.rates v).Nonempty

/-- Left endpoint aⱼ, used under (1.10). -/
def lower (b : Bounds p m) (v : Vertex p m) : ℝ := sInf (b.rates v)

/-- Right endpoint bⱼ, infinite on a purely slow component. -/
def upper (b : Bounds p m) (v : Vertex p m) : WithTop ℝ :=
  if b.HasFast v then ↑(sSup (b.rates v)) else ⊤

/-- Test (1.11). A directed path between different components has no return path. -/
def Ordered (b : Bounds p m) : Prop :=
  ∀ v w, b.Reaches v w → ¬ b.Reaches w v → (b.lower v : WithTop ℝ) < b.upper w

end Bounds

/-! ## Product, charts and fields -/

/-- Arbitrary positive finite dimensions of the p slow and m fast blocks. -/
structure Dims (p m : ℕ) where
  k : Fin p → ℕ
  q : Fin m → ℕ
  kpos : ∀ a, 0 < k a
  qpos : ∀ i, 0 < q i

/-- A single real Euclidean block. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The slow torus, with periods 2π in every coordinate. -/
abbrev Phase (n : Dims p m) := ∀ a, Fin (n.k a) → AddCircle (2 * Real.pi)

/-- Lifted phases, also the space of slow velocities in flat coordinates. -/
abbrev Lift (n : Dims p m) := ∀ a, E (n.k a)

/-- Fast displacements in the ambient space, without a radius restriction. -/
abbrev Fast (n : Dims p m) := ∀ i, E (n.q i)

/-- Product in lifted coordinates. -/
abbrev State (n : Dims p m) := Lift n × Fast n

/-- A pair (F,G) defined on torus states. Values away from the required
neighborhood are arbitrary unless global hypotheses are imposed. -/
abbrev Field (n : Dims p m) := Phase n → Fast n → State n

/-- A function over the whole torus. Range and dynamics are imposed separately. -/
abbrev Graph (n : Dims p m) := Phase n → Fast n

variable {n : Dims p m}

/-- Projection from the universal cover to the torus. -/
def wrap (x : Lift n) : Phase n := fun a j => (x a j : AddCircle (2 * Real.pi))

/-- Column d of shortest flat distances. Each coordinate uses circle distance,
and the square root combines the independently minimized coordinate distances. -/
def distances (x y : Phase n) : Fin p → ℝ :=
  fun a => Real.sqrt (∑ j, dist (x a j) (y a j) ^ 2)

/-- Column of block lengths. -/
def lengths (z : Fast n) : Fin m → ℝ := fun i => ‖z i‖

/-- Product of closed fast balls with the given centers and radii. -/
def balls (center : Fast n) (r : Fin m → ℝ) : Set (Fast n) :=
  {z | lengths (z - center) ≤ r}

/-- Definition 1.1 uses the prescribed radii and zero centers. -/
def Data.product (d : Data p m) (n : Dims p m) : Set (Fast n) :=
  balls (0 : Fast n) d.radii

/-- The lifted product. All slow variables are free. -/
def tube (Z : Set (Fast n)) : Set (State n) := {y | y.2 ∈ Z}

/-- The periodic lift of the unscaled pair (F,G). -/
def lifted (f : Field n) (y : State n) : State n := f (wrap y.1) y.2

/-- C¹ on an open neighborhood of the entire product, including its boundary. -/
def C1Near (Z : Set (Fast n)) (f : Field n) : Prop :=
  ∃ O : Set (State n), IsOpen O ∧ tube Z ⊆ O ∧ ContDiffOn ℝ 1 (lifted f) O

/-- Derivative of slow row a in slow block c. -/
def Fx (f : Field n) (y : State n) (a c : Fin p) : E (n.k c) →L[ℝ] E (n.k a) :=
  fderiv ℝ (fun v => (lifted f (Function.update y.1 c v, y.2)).1 a) (y.1 c)

/-- Derivative of slow row a in fast block i. -/
def Fz (f : Field n) (y : State n) (a : Fin p) (i : Fin m) : E (n.q i) →L[ℝ] E (n.k a) :=
  fderiv ℝ (fun v => (lifted f (y.1, Function.update y.2 i v)).1 a) (y.2 i)

/-- Derivative of fast row i in slow block a. -/
def Gx (f : Field n) (y : State n) (i : Fin m) (a : Fin p) : E (n.k a) →L[ℝ] E (n.q i) :=
  fderiv ℝ (fun v => (lifted f (Function.update y.1 a v, y.2)).2 i) (y.1 a)

/-- Derivative of fast row i in fast block j. -/
def Gz (f : Field n) (y : State n) (i j : Fin m) : E (n.q j) →L[ℝ] E (n.q i) :=
  fderiv ℝ (fun v => (lifted f (y.1, Function.update y.2 j v)).2 i) (y.2 j)

/-- The six derivative inequalities at a lifted state. Pairing with the
same real vector on both sides of a derivative tests its symmetric part.
The parameter g gives the slow-to-fast bound at this state. -/
def DerivativeBounds (l : Loss m) (L : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix (Fin p) (Fin m) ℝ) (g : Fin m → Fin p → ℝ) (f : Field n) (y : State n) : Prop :=
  (∀ i (v : E (n.q i)), ⟪v, Gz f y i i v⟫_ℝ ≤ -l.γ i * ‖v‖ ^ 2) ∧
  (∀ i j, j ≠ i → ‖Gz f y i j‖ ≤ l.B i j) ∧
  (∀ i a, ‖Gx f y i a‖ ≤ g i a) ∧
  (∀ a (v : E (n.k a)), -L a a * ‖v‖ ^ 2 ≤ ⟪v, Fx f y a a v⟫_ℝ) ∧
  (∀ a c, c ≠ a → ‖Fx f y a c‖ ≤ L a c) ∧
  (∀ a i, ‖Fz f y a i‖ ≤ P a i)

/-- The forcing bound at zero displacement for every phase. -/
def Data.Forcing (d : Data p m) (f : Field n) : Prop :=
  ∀ x i, ‖(f x 0).2 i‖ ≤ d.ε * d.f i

/-- Exactly the field conditions of Definition 1.1, with the gain evaluated
at the actual displacement. Forward invariance is a consequence. -/
def Data.Admissible (d : Data p m) (f : Field n) : Prop :=
  C1Near (d.product n) f ∧ d.Forcing f ∧
  ∀ y ∈ tube (d.product n), DerivativeBounds d.loss d.L d.P (d.gain (lengths y.2)) f y

/-- Real analyticity everywhere and (1.4) on the full ambient space. -/
def Data.GlobalAnalytic (d : Data p m) (f : Field n) : Prop :=
  AnalyticOnNhd ℝ (lifted f) univ ∧ d.Forcing f ∧
  ∀ y, DerivativeBounds d.loss d.L d.P (d.gain (lengths y.2)) f y

/-! ## Dynamics and vertical errors -/

/-- Fast-time right hand side (ε F, G) of (1.1) on the cover. -/
def velocity (ε : ℝ) (f : Field n) (y : State n) : State n :=
  (ε • (lifted f y).1, (lifted f y).2)

/-- A lifted classical trajectory on the specified interval. At finite endpoints
the derivative is relative to that interval. Values outside it are immaterial. -/
def Solves (ε : ℝ) (f : Field n) (I : Set ℝ) (y : ℝ → State n) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt y (velocity ε f (y t)) I t

/-- Forward existence throughout the product and invariance under every solution
segment starting there. -/
def Forward (ε : ℝ) (f : Field n) (Z : Set (Fast n)) : Prop :=
  (∀ u ∈ tube Z, ∃ y, y 0 = u ∧ Solves ε f (Ici 0) y ∧ ∀ t ≥ 0, y t ∈ tube Z) ∧
  ∀ s ≥ 0, ∀ y, Solves ε f (Icc 0 s) y → y 0 ∈ tube Z → y s ∈ tube Z

/-- The given-product variant on p. 7. Here F itself is the slow velocity in
fast time, so the multiplier in the lifted equation is one. -/
def Bounds.OnProduct (b : Bounds p m) (Z : Set (Fast n)) (f : Field n) : Prop :=
  C1Near Z f ∧ Forward 1 f Z ∧
  ∀ y ∈ tube Z, DerivativeBounds b.loss b.A b.U (fun i a => b.V i a) f y

/-- A continuous graph over the whole torus with complete orbits on it
through every point. The range can be anywhere in the ambient fast space. -/
def Invariant (ε : ℝ) (f : Field n) (ψ : Graph n) : Prop :=
  Continuous ψ ∧ ∀ x : Lift n, ∃ y : ℝ → State n,
    y 0 = (x, ψ (wrap x)) ∧ Solves ε f univ y ∧
    ∀ t, (y t).2 = ψ (wrap (y t).1)

/-- Invariant graph whose values lie in the specified fast product. -/
def InProduct (ε : ℝ) (f : Field n) (Z : Set (Fast n)) (ψ : Graph n) : Prop :=
  Invariant ε f ψ ∧ ∀ x, ψ x ∈ Z

/-- The state has a classical history on the full past half-line in the product. -/
def HasPast (ε : ℝ) (f : Field n) (Z : Set (Fast n)) (u : State n) : Prop :=
  ∃ y : ℝ → State n, y 0 = u ∧ Solves ε f (Iic 0) y ∧ ∀ t ≤ 0, y t ∈ tube Z

/-- Block errors relative to the graph at the current slow state. -/
def errors (ψ : Graph n) (u : State n) : Fin m → ℝ :=
  lengths (u.2 - ψ (wrap u.1))

/-- Global Lipschitz continuity in the maxima of the block distances. -/
def GraphLip (ψ : Graph n) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, ‖lengths (ψ x - ψ y)‖ ≤ K * ‖distances x y‖

/-- Failure of a Lipschitz bound based at x, even in arbitrarily small neighborhoods. -/
def NotLipAt (ψ : Graph n) (x : Phase n) : Prop :=
  ∀ K : ℝ, 0 < K → ∀ r : ℝ, 0 < r → ∃ y,
    ‖distances x y‖ < r ∧ K * ‖distances x y‖ < ‖lengths (ψ x - ψ y)‖

/-- Continuous Fréchet differentiability in flat coordinates on the whole torus. -/
def GraphC1 (ψ : Graph n) : Prop := ContDiff ℝ 1 (fun x : Lift n => ψ (wrap x))

/-- Positive conclusions of Theorem 1.3. Constants apply to every field in the
specified family at these fixed dimensions. The bound is absolute. -/
def ExistenceEstimate (n : Dims p m) (ε : ℝ) (Z : Set (Fast n)) (family : Field n → Prop) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f, family f →
    ∃ ψ, InProduct ε f Z ψ ∧
      (∀ φ, InProduct ε f Z φ → φ = ψ) ∧
      (∀ u, u.2 = ψ (wrap u.1) ↔ HasPast ε f Z u) ∧
      ∀ s ≥ 0, ∀ y, Solves ε f (Icc 0 s) y → y 0 ∈ tube Z →
        ‖errors ψ (y s)‖ ≤ C * Real.exp (-c * s)

/-! ## Regularity and first-order sharpness -/

/-- A nonnegative solution of (1.12). -/
def Bounds.Riccati (b : Bounds p m) (S : Matrix (Fin m) (Fin p) ℝ) : Prop :=
  Nonneg S ∧ b.loss.D * S = b.V + S * b.A + S * b.U * S

/-- The fast comparison matrix H. -/
def Bounds.H (b : Bounds p m) (S : Matrix (Fin m) (Fin p) ℝ) :=
  b.loss.D - S * b.U

/-- Least among *all* nonnegative solutions, with the strict stability conclusion. -/
def Bounds.LeastStable (b : Bounds p m) (S : Matrix (Fin m) (Fin p) ℝ) : Prop :=
  b.Riccati S ∧ (∀ R, b.Riccati R → ∀ i a, S i a ≤ R i a) ∧ sa (-(b.H S)) < 0

/-- The matrix exponential in (1.13) at fast time s. -/
def Bounds.propagator (b : Bounds p m) (S : Matrix (Fin m) (Fin p) ℝ) (s : ℝ) :=
  NormedSpace.exp ((-s) • b.H S)

/-- Both inequalities of (1.13) on the C¹ invariant graph. The second
compares errors above the trajectory's own phase at the two times. -/
def RegularityEstimate (b : Bounds p m) (S : Matrix (Fin m) (Fin p) ℝ)
    (ε : ℝ) (Z : Set (Fast n)) (f : Field n) : Prop :=
  ∃ ψ, InProduct ε f Z ψ ∧ GraphLip ψ ∧ GraphC1 ψ ∧
    (∀ x y, lengths (ψ x - ψ y) ≤ S *ᵥ distances x y) ∧
    ∀ s ≥ 0, ∀ y, Solves ε f (Icc 0 s) y → y 0 ∈ tube Z →
      errors ψ (y s) ≤ b.propagator S s *ᵥ errors ψ (y 0)

/-- One scalar in every block for the global obstruction of §3. -/
def scalar (p m : ℕ) : Dims p m := ⟨fun _ => 1, fun _ => 1, fun _ => Nat.zero_lt_one,
  fun _ => Nat.zero_lt_one⟩

/-- One slow coordinate and two fast coordinates per respective block in §4.3. -/
def planar (p m : ℕ) : Dims p m := ⟨fun _ => 1, fun _ => 2, fun _ => Nat.zero_lt_one,
  fun _ => Nat.zero_lt_succ 1⟩

/-- A real analytic field of Definition 1.1 in the dimensions used in Theorem 1.4. -/
def Data.AnalyticMember (d : Data p m) (f : Field (planar p m)) : Prop :=
  d.Admissible f ∧ AnalyticOnNhd ℝ (lifted f) (tube (d.product (planar p m)))

/-- Phase perturbation δv modulo 2π in the scalar slow blocks. -/
def phaseStep (m : ℕ) (v : Fin p → ℝ) (δ : ℝ) : Phase (planar p m) :=
  fun a _ => ((δ * v a : ℝ) : AddCircle (2 * Real.pi))

/-- The perturbations on the fast circles from §4.3, used only as δ tends to zero.
The radial change is second order. -/
def fastStep (p : ℕ) (r w : Fin m → ℝ) (δ : ℝ) : Fast (planar p m) :=
  fun i => !₂[Real.sqrt ((r i) ^ 2 - (δ * w i) ^ 2), δ * w i]

/-- One system and graph at the equilibrium (0, εh) attain both comparisons.
The perturbations for a fast direction are chosen once for all fixed observation times. -/
def Data.Attains (d : Data p m) (S : Matrix (Fin m) (Fin p) ℝ)
    (f : Field (planar p m)) (ψ : Graph (planar p m)) : Prop :=
  ψ 0 = (fun i => !₂[d.radii i, 0]) ∧ f 0 (ψ 0) = 0 ∧
  (∀ v : Fin p → ℝ, 0 ≤ v →
    Tendsto (fun δ : ℝ => δ⁻¹ • distances (phaseStep m v δ) 0) (𝓝[>] 0) (𝓝 v) ∧
    Tendsto (fun δ : ℝ => δ⁻¹ • lengths (ψ (phaseStep m v δ) - ψ 0))
      (𝓝[>] 0) (𝓝 (S *ᵥ v))) ∧
  ∀ w : Fin m → ℝ, 0 ≤ w → ∃ y : ℝ → ℝ → State (planar p m),
    (∀ᶠ δ in 𝓝[>] (0 : ℝ),
      y δ 0 = (0, fastStep p d.radii w δ) ∧ Solves d.ε f (Ici 0) (y δ) ∧
      ∀ t ≥ 0, y δ t ∈ tube (d.product (planar p m))) ∧
    ∀ s ≥ 0, Tendsto (fun δ : ℝ => δ⁻¹ • errors ψ (y δ s))
      (𝓝[>] 0) (𝓝 (d.bounds.propagator S s *ᵥ w))

/-! ## The two principal statements -/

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
  -- Candidate hole for all of Theorem 1.3. No proof is asserted.
  sorry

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
  -- Candidate hole for all of Theorem 1.4. No proof is asserted.
  sorry

end DirectedFastSlow

end
