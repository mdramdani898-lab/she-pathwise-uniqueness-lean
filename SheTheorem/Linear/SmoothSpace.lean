module
public import SheTheorem.WeightedWalsh
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear.Smooth
open WeightedConvolution

theorem measure_zero : spatialMeasure 0 = (volume : Measure ℝ) := by
  simp [spatialMeasure,stabilityWeight]

abbrev op (ε : ℝ≥0) := heatOp (a := 0) le_rfl ε.property

theorem contract (ε : ℝ≥0) (f : Space 0) : ‖op ε f‖ ≤ ‖f‖ := by
  have h := heatAverage_L2 (a := 0) le_rfl ε.property
    (Lp.stronglyMeasurable f).measurable (Lp.memLp f)
  change ‖h.1.toLp _‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have he := norm_toLp_sq (Lp.memLp f)
  rw [Lp.toLp_coeFn] at he
  rw [norm_toLp_sq,he]
  simpa using h.2

theorem smooth_measurable {α : Type*} [MeasurableSpace α] {g : α → ℝ → ℝ}
    (hg : Measurable (Function.uncurry g)) (ε : ℝ≥0) :
    Measurable (Function.uncurry fun z => heatAverage (g z) ε) := by
  have h : Measurable (fun p : (α × ℝ) × ℝ => heatKernel 1 p.2 *
      g p.1.1 (p.1.2 - √(ε:ℝ) * p.2)) :=
    ((continuous_heatKernel zero_lt_one).measurable.comp measurable_snd).mul
      (hg.comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub
        (measurable_const.mul measurable_snd))))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

private theorem compact_limit {g : ℝ → ℝ} (hc : Continuous g) (hk : HasCompactSupport g)
    (hg : MemLp g 2 (spatialMeasure 0)) :
    Tendsto (fun ε => op ε (hg.toLp _)) (𝓝 0) (𝓝 (hg.toLp _)) := by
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
  have hlim : Tendsto (fun ε : ℝ≥0 => ∫ x, g x * heatAverage g ε x ∂spatialMeasure 0)
      (𝓝 0) (𝓝 (∫ x, g x ^ 2 ∂spatialMeasure 0)) := by
    rw [measure_zero]
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖ * B)
    · filter_upwards [] with ε
      exact (hc.measurable.mul ((smooth_measurable (g := fun _ : Unit => g)
        (hc.measurable.comp measurable_snd) ε).comp
          ((measurable_const (a := ())).prodMk measurable_id'))).aestronglyMeasurable
    · filter_upwards [] with ε
      filter_upwards [] with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb _ _) (norm_nonneg _)
    · exact (hc.integrable_of_hasCompactSupport hk).norm.mul_const _
    · filter_upwards [] with x
      simpa only [Pi.mul_apply,Function.comp_apply,NNReal.coe_zero,heatAverage_zero,sq] using!
        ((continuous_const (y := g x)).mul ((ht x).comp NNReal.continuous_coe)).tendsto 0
  let f := hg.toLp g
  have he (ε : ℝ≥0) : ⟪op ε f,f⟫_ℝ = ∫ x, g x * heatAverage g ε x ∂spatialMeasure 0 := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp,heatOp_row (a := 0) le_rfl ε.property f hg.coeFn_toLp] with x hx hy
    change f x = g x at hx
    change op ε f x = _ at hy
    rw [Real.inner_apply,hx,hy,mul_comm]
    rfl
  rw [← norm_toLp_sq hg] at hlim
  rw [tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun ε : ℝ≥0 => 2 * ‖f‖^2 - 2 * ⟪op ε f,f⟫_ℝ) (𝓝 0) (𝓝 0) := by
    simp only [he]
    have hh :=
      (tendsto_const_nhds (x := 2 * ‖f‖^2)).sub (hlim.const_mul 2)
    change Tendsto _ _ (𝓝 (2 * ‖f‖^2 - 2 * ‖f‖^2)) at hh
    rwa [sub_self] at hh
  refine squeeze_zero (fun _ => dist_nonneg) (fun ε => ?_) (by simpa using h.sqrt)
  rw [dist_eq_norm]
  apply Real.le_sqrt_of_sq_le
  rw [norm_sub_sq_real]
  nlinarith [contract ε f,norm_nonneg (op ε f)]


/-- Strong continuity at zero in the *unweighted* spatial noise coordinate. -/
theorem op_limit (f : Space 0) : Tendsto (fun ε => op ε f) (𝓝 0) (𝓝 f) := by
  have : (spatialMeasure 0).Regular := by rw [measure_zero]; infer_instance
  rw [Metric.tendsto_nhds]
  intro d hd
  obtain ⟨g,hk,he,hc,hg⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ε := ENNReal.ofReal (d/4)) (by positivity)
  let u := hg.toLp g
  have hu : dist f u ≤ d/4 := by
    rw [← Lp.edist_toLp_toLp _ _ (Lp.memLp f) hg,Lp.toLp_coeFn] at he
    simpa [u,edist_dist,ENNReal.toReal_ofReal (show 0 ≤ d/4 by positivity)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  filter_upwards [Metric.tendsto_nhds.mp (compact_limit hc hk hg) (d/4) (by positivity)] with ε hε
  have hd' : dist (op ε f) (op ε u) ≤ dist f u := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact contract _ _
  apply (dist_triangle4 _ (op ε u) u _).trans_lt
  rw [dist_comm u f]
  change dist (op ε u) u < d/4 at hε
  linarith

end SheTheorem.Linear.Smooth
