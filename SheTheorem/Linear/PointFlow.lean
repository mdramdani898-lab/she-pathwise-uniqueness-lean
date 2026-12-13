module
public import SheTheorem.Linear.PointNoise

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear.Point
open WeightedConvolution

variable {a δ u : ℝ}

namespace Probe
variable (L : Probe a)

def flow (u z : ℝ) := heatAverage L.k u z

theorem continuous_flow : Continuous (Function.uncurry L.flow) := by
  obtain ⟨C,hC,h⟩ := L.bound
  have hb (z : ℝ) : ‖L.k z‖ ≤ C :=
    (h z).trans (mul_le_of_le_one_right hC ((le_abs_self _).trans (norm_stabilityWeight_le L.pos.le z)))
  change Continuous fun p : ℝ × ℝ => ∫ y, heatKernel 1 y * L.k (p.2 - √p.1*y)
  apply continuous_of_dominated (bound := fun z => heatKernel 1 z * C) _ _
    ((heatKernel_integrable zero_lt_one).mul_const C)
  · filter_upwards [] with y
    exact continuous_const.mul (L.cont.comp (continuous_snd.sub
      ((continuous_sqrt.comp continuous_fst).mul continuous_const)))
  · intro p
    exact ((continuous_heatKernel zero_lt_one).mul
      (L.cont.comp (continuous_const.sub (continuous_const.mul continuous_id')))).aestronglyMeasurable
  · intro p
    filter_upwards [] with y
    rw [norm_mul,Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hb _) (heatKernel_nonneg _ _)

@[simp] theorem flow_zero (z : ℝ) : L.flow 0 z = L.k z := heatAverage_zero _ _

theorem flow_bound {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc 0 T, ∀ z, ‖L.flow u z‖ ≤ C * stabilityWeight a z := by
  obtain ⟨C,hC,h⟩ := L.bound
  refine ⟨C*exp (a^2*T/2),by positivity,fun u hu z => ?_⟩
  have hw := (stabilityWeight_pos a z).le
  rcases hu.1.eq_or_lt with e|hp
  · subst u
    rw [flow_zero]
    exact (h z).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hC (Real.one_le_exp (by positivity))) hw)
  rw [flow,heatAverage_eq _ hp,mul_assoc]
  have hi := (integrable_heatWeight L.pos.le hp z).const_mul C
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun y => ?_)).trans ?_
  · rw [norm_mul,Real.norm_of_nonneg (heatKernel_nonneg _ _),mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (h _) (heatKernel_nonneg _ _)
  rw [integral_const_mul,← heatAverage_eq _ hp]
  refine mul_le_mul_of_nonneg_left ((heatAverage_stabilityWeight_le L.pos.le hp.le z).trans ?_) hC
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu.2 (sq_nonneg _)) (by norm_num))) hw

theorem on_kernel (hu : 0 < u) (z : ℝ) :
    L.test (fun y => heatKernel u (y-z)) = L.flow u z := by
  rw [flow,heatAverage_eq_sub _ hu]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [show z-y = -(y-z) by ring,heatKernel_neg,mul_comm]

end Probe

variable (ha : 0 < a) (hd : 0 < δ)

theorem heat_flow (x z : ℝ) (hu : 0 ≤ u) :
    (heat ha hd x).flow u z = heatKernel (δ+u) (x-z) := by
  rcases hu.eq_or_lt with e|hp
  · subst u; rw [Probe.flow_zero,add_zero]; rfl
  rw [← Probe.on_kernel _ hp]
  exact integral_heatKernel_mul_heatKernel hd hp x z

theorem second_flow (x z : ℝ) (hu : 0 ≤ u) :
    (second ha hd x).flow u z = kernelDD (δ+u) (x-z) := by
  rcases hu.eq_or_lt with e|hp
  · subst u; rw [Probe.flow_zero,add_zero]; rfl
  let f (y : ℝ) := heatKernel u (y-z)
  have hf : MemLp f 2 (spatialMeasure a) := by
    have hc : Continuous f := (continuous_heatKernel hp).comp (continuous_id'.sub continuous_const)
    rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable,
      spatial_integrable_iff]
    exact kernel_sq_integrable ha.le hp z
  have he : heatAverage f δ = fun w => heatKernel (δ+u) (w-z) := by
    funext w
    rw [heatAverage_eq_sub _ hd]
    exact integral_heatKernel_mul_heatKernel hd hp w z
  have hu' := add_pos hd hp
  have hk (w : ℝ) : HasDerivAt (fun v => heatKernel (δ+u) (v-z)) (kernelD (δ+u) (w-z)) w := by
    simpa only [Function.comp_def,mul_one,kernelD] using!
      (hasDerivAt_heatKernel hu' (w-z)).comp w ((hasDerivAt_id' w).sub_const z)
  rw [← Probe.on_kernel _ hp,← second_eq ha hd x hf,he,
    show deriv (fun v => heatKernel (δ+u) (v-z)) = fun w => kernelD (δ+u) (w-z) from
      funext fun w => (hk w).deriv]
  apply HasDerivAt.deriv
  simpa only [Function.comp_def,mul_one] using!
    (hasDerivAt_kernelD hu' (x-z)).comp x ((hasDerivAt_id' x).sub_const z)

theorem generator (x z : ℝ) (hu : 0 < u) :
    HasDerivAt (fun v => (heat ha hd x).flow v z)
      ((1/2) * (second ha hd x).flow u z) u := by
  rw [second_flow _ _ _ _ hu.le]
  have h : HasDerivAt (fun v => heatKernel (δ+v) (x-z))
      ((1/2) * kernelDD (δ+u) (x-z)) u := by
    simpa only [Function.comp_def,mul_one] using!
      (hasDerivAt_heatKernel_time (add_pos hd hu) (x-z)).comp u ((hasDerivAt_id' u).const_add δ)
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hu] with v hv
  exact heat_flow _ _ _ _ (le_of_lt hv)

end SheTheorem.Linear.Point
