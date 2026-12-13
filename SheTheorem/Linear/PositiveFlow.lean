module
public import SheTheorem.Linear.ItoWeighted

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear.Ito
open WeightedConvolution HilbertIntegral Point


variable {a : ℝ}

abbrev flow (ha : 0 < a) (δ : ℝ≥0) := heatOp ha.le δ.property

theorem flow_bound (ha : 0 < a) :
    ∀ᶠ δ : ℝ≥0 in 𝓝 0, ‖flow ha δ‖ ≤ 2 := by
  have h : Continuous (fun δ : ℝ≥0 => √(exp (a^2*(δ:ℝ)/2))) := by fun_prop
  filter_upwards [(h.tendsto 0).eventually (gt_mem_nhds (show √(exp (a^2*((0:ℝ≥0):ℝ)/2)) < 2 by norm_num))] with δ hδ
  have he : ‖flow ha δ‖ ≤ √(exp (a^2*(δ:ℝ)/2)) :=
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  exact he.trans (le_of_lt hδ)

private theorem compact_limit (ha : 0 < a) {g : ℝ → ℝ} (hc : Continuous g) (hk : HasCompactSupport g)
    (hg : MemLp g 2 (spatialMeasure a)) :
    Tendsto (fun ε => flow ha ε (hg.toLp _)) (𝓝 0) (𝓝 (hg.toLp _)) := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hc
  have hi := (heatKernel_integrable zero_lt_one).mul_const B
  have hd (t x z : ℝ) : ‖heatKernel 1 z * g (x - √t * z)‖ ≤ heatKernel 1 z * B := by
    rw [norm_mul,Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hB _) (heatKernel_nonneg _ _)
  have hm (t x : ℝ) := ((continuous_heatKernel zero_lt_one).mul
    (hc.comp (continuous_const (y := x) |>.sub (continuous_const (y := √t) |>.mul continuous_id'))))
  have ht (x : ℝ) : Continuous fun t => heatAverage g t x := by
    apply continuous_of_dominated (bound := fun z => heatKernel 1 z * B) _ _ hi
    · filter_upwards [] with z
      exact continuous_const.mul (hc.comp
        (continuous_const.sub (Real.continuous_sqrt.mul continuous_const)))
    · exact fun t => (hm t x).aestronglyMeasurable
    · intro t; exact Eventually.of_forall (hd t x)
  have hb (t x : ℝ) : ‖heatAverage g t x‖ ≤ B := by
    have h := norm_integral_le_of_norm_le hi (Eventually.of_forall (hd t x))
    simpa only [heatAverage,integral_mul_const,heatKernel_mass zero_lt_one,one_mul] using h

  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial ha
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun δ : ℝ≥0 => ∫ x, (heatAverage g δ x - g x)^2 ∂spatialMeasure a)
      (𝓝 0) (𝓝 0) := by
    rw [← integral_zero ℝ ℝ (μ := spatialMeasure a)]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (2*B)^2)
    · filter_upwards [] with δ
      have hm' : Measurable (heatAverage g δ) := (Smooth.smooth_measurable
        (g := fun _ : Unit => g) (hc.measurable.comp measurable_snd) δ).comp
          ((measurable_const (a := ())).prodMk measurable_id')
      exact ((hm'.sub hc.measurable).pow_const 2).aestronglyMeasurable
    · filter_upwards [] with δ
      filter_upwards [] with x
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (by linarith [hb δ x,hB x])) 2
    · exact integrable_const _
    · filter_upwards [] with x
      simpa using ((((ht x).comp NNReal.continuous_coe).tendsto 0).sub_const (g x)).pow 2
  have he := h.sqrt
  rw [Real.sqrt_zero] at he
  apply he.congr
  intro δ
  let f := hg.toLp g
  have hm := (Lp.memLp (flow ha δ f - f))
  have hi := norm_toLp_sq hm
  rw [Lp.toLp_coeFn] at hi
  refine Eq.trans ?_ (Real.sqrt_sq (norm_nonneg (flow ha δ f - f)))
  rw [hi]
  congr 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (flow ha δ f) f,heatOp_row ha.le δ.property f hg.coeFn_toLp,
    hg.coeFn_toLp] with x hx hy hz
  change f x = g x at hz
  change flow ha δ f x = _ at hy
  rw [hx,Pi.sub_apply,hy,hz]
  rfl

theorem flow_limit (ha : 0 < a) (f : Space a) :
    Tendsto (fun δ => flow ha δ f) (𝓝 0) (𝓝 f) := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial ha
  rw [Metric.tendsto_nhds]
  intro d hd
  obtain ⟨g,hk,he,hc,hg⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ε := ENNReal.ofReal (d/5)) (by positivity)
  let u := hg.toLp g
  have hu : dist f u ≤ d/5 := by
    rw [← Lp.edist_toLp_toLp _ _ (Lp.memLp f) hg,Lp.toLp_coeFn] at he
    simpa [u,edist_dist,ENNReal.toReal_ofReal (show 0 ≤ d/5 by positivity)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  filter_upwards [Metric.tendsto_nhds.mp (compact_limit ha hc hk hg) (d/5) (by positivity),
    flow_bound ha] with δ hδ hb
  have hd' : dist (flow ha δ f) (flow ha δ u) ≤ 2 * dist f u := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact ((flow ha δ).le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  apply (dist_triangle4 _ (flow ha δ u) u _).trans_lt
  rw [dist_comm u f]
  change dist (flow ha δ u) u < d/5 at hδ
  linarith

end SheTheorem.Linear.Ito
