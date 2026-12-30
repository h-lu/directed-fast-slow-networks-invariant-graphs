module

public import Network.Extension
public import Mathlib.Analysis.ODE.ExistUnique
public import TauCeti.Analysis.ODE.InitialCondition

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! Auxiliary global flow and identification of solutions with relative derivatives. -/

variable {p m : ℕ} {n : Dims p m} {Z : Set (Fast n)} {f : Field n} {ε : ℝ}

theorem Solves.mono {I J : Set ℝ} {y : ℝ → State n} (h : Solves ε f I y)
    (hs : J ⊆ I) : Solves ε f J y := fun t ht => (h t (hs ht)).mono hs

theorem Solves.continuousOn {I : Set ℝ} {y : ℝ → State n} (h : Solves ε f I y) :
    ContinuousOn y I := fun t ht => (h t ht).continuousWithinAt

theorem Solves.hasDerivAt {y : ℝ → State n} (h : Solves ε f univ y) (t : ℝ) :
    HasDerivAt y (velocity ε f (y t)) t :=
  (h t (mem_univ t)).hasDerivAt univ_mem

namespace Extension

variable (e : Extension ε f Z)

def flow (u : State n) : ℝ → State n := ODE.globalSolution (lifted e.g) e.lip u

@[simp] theorem flow_zero (u : State n) : e.flow u 0 = u :=
  ODE.globalSolution_zero _ _ _

theorem flow_add (u : State n) (t s : ℝ) :
    e.flow u (t + s) = e.flow (e.flow u t) s := ODE.globalSolution_add _ _ _ _ _

theorem flow_deriv (u : State n) (t : ℝ) :
    HasDerivAt (e.flow u) (lifted e.g (e.flow u t)) t := ODE.hasDerivAt_globalSolution _ _ _ _

theorem flow_cont (u : State n) : Continuous (e.flow u) :=
  continuous_iff_continuousAt.mpr fun t => (e.flow_deriv u t).continuousAt

theorem flow_C1 : ContDiff ℝ 1 (fun u : State n × ℝ => e.flow u.1 u.2) := by
  simpa [flow] using ODE.contDiff_globalSolution (n := 0) (lifted e.g) e.lip (by simpa using e.smooth)

theorem flow_cont_at_time (s : ℝ) : Continuous (fun u => e.flow u s) :=
  e.flow_C1.continuous.comp (continuous_id.prodMk continuous_const)

theorem on_tube {u : State n} (hu : u ∈ tube Z) : lifted e.g u = velocity ε f u :=
  (e.near u hu).self_of_nhds

theorem flow_solves {u : State n} {I : Set ℝ} (h : ∀ t ∈ I, e.flow u t ∈ tube Z) :
    Solves ε f I (e.flow u) := by
  intro t ht
  rw [← e.on_tube (h t ht)]
  exact (e.flow_deriv _ _).hasDerivWithinAt

theorem flow_translate (u : State n) {d : Lift n} (hd : wrap d = 0) (t : ℝ) :
    e.flow (u + (d,0)) t = e.flow u t + (d,0) := by
  have h := ODE_solution_unique_univ (v := fun _ => lifted e.g) (s := fun _ => univ)
    (f := e.flow (u + (d,0))) (g := fun s => e.flow u s + (d,0)) (t₀ := 0)
    (fun _ => e.lip.lipschitzOnWith)
    (fun s => ⟨e.flow_deriv _ _, trivial⟩)
    (fun s => ⟨by rw [lifted_shift e.g hd]; exact (e.flow_deriv u s).add_const _, trivial⟩)
    (by simp)
  exact congrFun h t

theorem agree_of_past {y : ℝ → State n} (hy : Solves ε f (Iic 0) y)
    (hz : ∀ s ≤ 0, y s ∈ tube Z) (t : ℝ) (ht : t ≤ 0) : y t = e.flow (y 0) t := by
  have he : EqOn y (e.flow (y 0)) (Icc t 0) := by
    apply ODE_solution_unique_of_mem_Icc_left (v := fun _ => lifted e.g) (s := fun _ => univ)
      (fun _ _ => e.lip.lipschitzOnWith) (hy.continuousOn.mono Icc_subset_Iic_self)
      _ (fun _ _ => trivial) (e.flow_cont _).continuousOn
      (fun _ _ => (e.flow_deriv _ _).hasDerivWithinAt) (fun _ _ => trivial) (by simp)
    intro r hr
    rw [e.on_tube (hz r hr.2)]
    exact (hy r hr.2).mono (Iic_subset_Iic.mpr hr.2)
  exact he (left_mem_Icc.mpr ht)

/-- Equality is propagated as long as coincident points are in the tube.
This applies when either the original or the extended solution stays there. -/
theorem agree {u : State n} {y : ℝ → State n} {s : ℝ}
    (hy : Solves ε f (Icc 0 s) y) (h0 : y 0 = u)
    (hz : ∀ t ∈ Ico 0 s, y t = e.flow u t → y t ∈ tube Z) :
    EqOn y (e.flow u) (Icc 0 s) := by
  let T := {t | y t = e.flow u t}
  have hT : IsClosed (T ∩ Icc 0 s) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_eq hy.continuousOn (e.flow_cont _).continuousOn
  have hsub : Icc 0 s ⊆ T := by
    apply hT.Icc_subset_of_forall_mem_nhdsWithin (show 0 ∈ T by simpa [T])
    rintro t ⟨he, ht⟩
    have hnear := e.near (y t) (hz t ht he)
    have hct := (hy t (Ico_subset_Icc_self ht)).continuousWithinAt
    have hle : 𝓝[>] t ≤ 𝓝[Icc 0 s] t := nhdsWithin_le_of_mem
      ((nhdsWithin_mono t Ioi_subset_Ici_self) (Icc_mem_nhdsGE_of_mem ht))
    have hloc : ∀ᶠ r in 𝓝[>] t, r ∈ Icc 0 s ∧ lifted e.g (y r) = velocity ε f (y r) :=
      (eventually_mem_nhdsWithin.filter_mono hle).and
        ((hct.tendsto.mono_left hle).eventually hnear)
    obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hloc
    have hbs := (hb' (right_mem_Ioc.mpr hb)).1.2
    have hts : Icc t b ⊆ Icc 0 s := Icc_subset_Icc ht.1 hbs
    have ha : EqOn y (e.flow u) (Icc t b) := by
      apply ODE_solution_unique (v := fun _ => lifted e.g) (fun _ => e.lip)
        (hy.continuousOn.mono hts) _ (e.flow_cont _).continuousOn
        (fun _ _ => (e.flow_deriv _ _).hasDerivWithinAt) he
      intro r hr
      have hv : lifted e.g (y r) = velocity ε f (y r) := by
        rcases hr.1.eq_or_lt with rfl | htr
        · exact hnear.self_of_nhds
        · exact (hb' ⟨htr, hr.2.le⟩).2
      rw [hv]
      exact ((hy.mono hts) r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hr)
    exact mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨b, hb, fun _ hr => ha (Ioc_subset_Icc_self hr)⟩
  exact fun _ ht => hsub ht

theorem flow_forward (hf : Forward ε f Z) {u : State n} (hu : u ∈ tube Z) (s : ℝ)
    (hs : 0 ≤ s) : e.flow u s ∈ tube Z := by
  obtain ⟨y, h0, hy, hz⟩ := hf.1 u hu
  have he := e.agree (hy.mono (J := Icc 0 s) Icc_subset_Ici_self) h0
    (fun _ ht _ => hz _ ht.1)
  rw [← he (right_mem_Icc.mpr hs)]
  exact hz s hs

theorem represents (hf : Forward ε f Z) {s : ℝ} {y : ℝ → State n}
    (hy : Solves ε f (Icc 0 s) y) (h0 : y 0 ∈ tube Z) :
    EqOn y (e.flow (y 0)) (Icc 0 s) :=
  e.agree hy rfl (fun t ht he => he.symm ▸ e.flow_forward hf h0 t ht.1)

end Extension

end DirectedFastSlow

end
