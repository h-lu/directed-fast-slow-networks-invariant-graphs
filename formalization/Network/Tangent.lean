module

public import Network.VarUnique
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

@[expose] public section

noncomputable section

open Set Filter Matrix
open scoped Matrix InnerProductSpace Topology Classical

namespace DirectedFastSlow

/-! A differentiable flow has the expected linearization. The difference
quotients and their time derivatives converge locally by joint strict
differentiability. Only C¹ regularity of the field is needed. -/

open Asymptotics

theorem secant_limit {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {L : E →L[ℝ] F}
    {x v : E} (hf : HasStrictFDerivAt f L x)
    {l : Filter ι} {a b : ι → E} {c : ι → ℝ}
    (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 x))
    (hv : Tendsto (fun i => c i • (a i - b i)) l (𝓝 v)) :
    Tendsto (fun i => c i • (f (a i) - f (b i))) l (𝓝 (L v)) := by
  have h := (hasStrictFDerivAt_iff_isLittleO.mp hf).comp_tendsto (ha.prodMk_nhds hb)
  have h' : (fun i => c i • (f (a i) - f (b i) - L (a i - b i))) =o[l]
      (fun i => c i • (a i - b i)) := by
    refine isLittleO_iff.mpr fun k hk => ?_
    filter_upwards [isLittleO_iff.mp h hk] with i hi
    simp only [norm_smul,mul_left_comm k]
    exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)
  have ht := (h'.norm_right.tendsto_zero_of_tendsto hv.norm).add ((L.continuous.tendsto _).comp hv)
  simpa only [Function.comp_def,map_smul,map_sub,smul_sub,sub_add_cancel,zero_add] using ht

variable {p m : ℕ} {n : Dims p m} {Z : Set (Fast n)} {ε : ℝ} {f : Field n}

namespace Extension

variable (e : Extension ε f Z)

def joint (w : State n × ℝ) : State n := e.flow w.1 w.2

def tangent (u : State n) (t : ℝ) : State n →L[ℝ] State n :=
  fderiv ℝ (fun w => e.flow w t) u

theorem flow_smooth_at_time (t : ℝ) : ContDiff ℝ 1 (fun w => e.flow w t) :=
  e.flow_C1.comp (contDiff_id.prodMk contDiff_const)

theorem flow_strict (u : State n) (t : ℝ) :
    HasStrictFDerivAt (fun w => e.flow w t) (e.tangent u t) u :=
  (e.flow_smooth_at_time t).hasStrictFDerivAt one_ne_zero

@[simp] theorem tangent_zero (u v : State n) : e.tangent u 0 v = v := by
  simp [tangent,fderiv_fun_id]

theorem tangent_joint (u v : State n) (t : ℝ) :
    e.tangent u t v = fderiv ℝ e.joint (u,t) (v,0) := by
  have h : ContDiff ℝ 1 e.joint := e.flow_C1
  have hd := ((h.differentiable one_ne_zero) (u,t)).hasFDerivAt.comp u
    ((hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const t u (𝕜 := ℝ)))
  unfold tangent
  exact congrArg (fun A : State n →L[ℝ] State n => A v) hd.fderiv

theorem tangent_cont (u v : State n) : Continuous (fun t => e.tangent u t v) := by
  simp only [tangent_joint]
  have hc : Continuous (fderiv ℝ e.joint) := e.flow_C1.continuous_fderiv one_ne_zero
  exact (hc.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const

theorem tangent_deriv (u v : State n) (t : ℝ) :
    HasDerivAt (fun s => e.tangent u s v)
      (fderiv ℝ (lifted e.g) (e.flow u t) (e.tangent u t v)) t := by
  let a := fun (δ : ℝ) => u + δ • v
  let X := fun (δ s : ℝ) => δ⁻¹ • (e.flow (a δ) s - e.flow u s)
  let Y := fun (δ s : ℝ) => δ⁻¹ • (lifted e.g (e.flow (a δ) s) - lifted e.g (e.flow u s))
  let G := fun s => fderiv ℝ (lifted e.g) (e.flow u s) (e.tangent u s v)
  let l := 𝓝[≠] (0:ℝ)
  have ha : Tendsto a l (𝓝 u) := by
    have hc : Continuous a := by unfold a; fun_prop
    simpa [a] using hc.continuousWithinAt (x := 0) (s := {0}ᶜ) |>.tendsto
  have hq : Tendsto (fun δ => δ⁻¹ • (a δ - u)) l (𝓝 v) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    unfold a
    rw [add_sub_cancel_left,inv_smul_smul₀ (show δ ≠ 0 from hδ)]
  have hX (s) : Tendsto (fun δ => X δ s) l (𝓝 (e.tangent u s v)) :=
    secant_limit (e.flow_strict u s) ha tendsto_const_nhds hq
  have hder (δ s : ℝ) : HasDerivAt (X δ) (Y δ s) s :=
    ((e.flow_deriv (a δ) s).fun_sub (e.flow_deriv u s)).const_smul δ⁻¹
  have hG : Continuous G :=
    ((e.smooth.continuous_fderiv one_ne_zero).comp (e.flow_cont u)).clm_apply (e.tangent_cont u v)
  have hA : Tendsto (fun z : ℝ × ℝ => (a z.1,z.2)) (l ×ˢ 𝓝 t) (𝓝 (u,t)) :=
    (ha.comp tendsto_fst).prodMk_nhds tendsto_snd
  have hB : Tendsto (fun z : ℝ × ℝ => (u,z.2)) (l ×ˢ 𝓝 t) (𝓝 (u,t)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_snd
  have hV : Tendsto (fun z : ℝ × ℝ => z.1⁻¹ • ((a z.1,z.2) - (u,z.2)))
      (l ×ˢ 𝓝 t) (𝓝 (v,0)) := by
    simpa only [Function.comp_def,Prod.mk_sub_mk,sub_self,Prod.smul_mk,smul_zero] using
      (hq.comp (tendsto_fst (g := 𝓝 t))).prodMk_nhds
        (tendsto_const_nhds (x := (0:ℝ)))
  have hj : ContDiff ℝ 1 e.joint := e.flow_C1
  have hV' := secant_limit (hj.hasStrictFDerivAt one_ne_zero) hA hB hV
  rw [← e.tangent_joint] at hV'
  have ha' := (hj.continuous.tendsto (u,t)).comp hA
  have hb' := (hj.continuous.tendsto (u,t)).comp hB
  have hY : Tendsto (fun z : ℝ × ℝ => Y z.1 z.2) (l ×ˢ 𝓝 t) (𝓝 (G t)) :=
    secant_limit (e.smooth.hasStrictFDerivAt one_ne_zero) ha' hb' hV'
  have hY' : TendstoUniformlyOnFilter Y G l (𝓝 t) :=
    tendstoUniformlyOnFilter_iff_tendsto.mpr
      ((((hG.tendsto t).comp tendsto_snd).prodMk_nhds hY).mono_right (nhds_le_uniformity _))
  exact hasDerivAt_of_tendstoUniformlyOnFilter hY' (Eventually.of_forall fun _ => hder _ _)
    (Eventually.of_forall hX)

end Extension

end DirectedFastSlow

end
