module

public import Network.PlanarSign
public import Network.ScalarLocal

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! The equilibrium at the boundary of the product and its complete orbit. -/

namespace Example

variable {p m : ℕ} {d : Data p m} {σ : ℝ} {ψ : Graph (uniform p m 2)}

def zStar (d : Data p m) : Fast (uniform p m 2) := fun i => !₂[d.radii i,0]
def origin (d : Data p m) : State (uniform p m 2) := (0,zStar d)

@[simp] theorem zStar_fst (d : Data p m) (i) : zStar d i 0 = d.radii i := rfl
@[simp] theorem zStar_snd (d : Data p m) (i) : zStar d i 1 = 0 := rfl
@[simp] theorem zStar_im (d : Data p m) : fastVal 1 (zStar d) = 0 := rfl
@[simp] theorem phaseSum_zero (σ : ℝ) (c : Fin p → ℝ) : phaseSum σ c 0 = 0 := by simp [phaseSum]

variable [NeZero m]

theorem zStar_mem (hd : d.Valid) : zStar d ∈ d.product _ := by
  refine zero_balls.mpr fun i => ?_
  apply le_of_sq_le_sq _ (hd.radii_pos i).le
  simp [plane_sq]

theorem plane_rest (hd : d.Valid) (σ) : planeField d σ 0 (zStar d) = 0 := by
  have he : planeField d σ 0 (zStar d) = lifted (planeField d σ) (origin d) :=
    by simp [lifted,origin]
  rw [he]
  apply Prod.ext
  · apply slowVal_injective
    change slowVal (slowField d σ univ (1 : Fin 2) 0 (wrap 0) (zStar d)) = 0
    rw [slowField_wrap,slowVal_ofSlow]
    funext a
    simp [drive,input]
  · funext i
    rw [plane_fast]
    ext k
    fin_cases k
    · simp [planeG,origin]
      have h := hd.balance i
      rw [mulVec,dotProduct] at h
      linarith only [h]
    · simp [planeG,origin]

theorem constant_solves (hd : d.Valid) (σ : ℝ) (I : Set ℝ) :
    Solves d.ε (planeField d σ) I (fun _ => origin d) := by
  intro t _
  have he : velocity d.ε (planeField d σ) (origin d) = 0 := by
    simp [velocity,lifted,origin,plane_rest hd]
  rw [he]
  exact (hasDerivAt_const t _).hasDerivWithinAt

theorem plane_graph_rest (hd : d.Valid) (hp : d.bounds.Passes) (hs : Small d σ)
    (hi : InProduct d.ε (planeField d σ) (d.product _) ψ) : ψ 0 = zStar d := by
  obtain ⟨_,_,_,_,h⟩ := hd.existence hp (uniform p m 2)
  obtain ⟨φ,_,hu,hh,_⟩ := h _ (plane_global hd hs).admissible
  have he := (hh (origin d)).mpr ⟨_,rfl,constant_solves hd σ _,fun _ _ => zStar_mem hd⟩
  rw [hu ψ hi]
  simpa only [origin,wrap_zero] using he.symm

theorem origin_flow (hd : d.Valid) (e : Extension d.ε (planeField d σ) (d.product _))
    (t) : e.flow (origin d) t = origin d := by
  symm
  rcases le_total t 0 with ht|ht
  · exact e.agree_of_past (constant_solves hd σ _) (fun _ _ => zStar_mem hd) t ht
  · exact e.agree (constant_solves hd σ (Icc 0 t)) rfl
      (fun _ _ _ => zStar_mem hd) (right_mem_Icc.mpr ht)

end Example

end DirectedFastSlow

end
