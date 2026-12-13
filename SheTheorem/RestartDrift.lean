module
public import SheTheorem.RestartEnvelope

@[expose] public section
open MeasureTheory Set Filter Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.WeightedConvolution
open HilbertIntegral
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {G : SolutionField Ω} {s r T : ℝ≥0} {a κ M : ℝ}

omit [IsProbabilityMeasure P] in
theorem rows_of_agrees {g : Ω → ℝ → ℝ} {X : State P a}
    (hm : Measurable (Function.uncurry g))
    (h : ∀ᵐ ω ∂P, (X ω : ℝ → ℝ) =ᵐ[spatialMeasure a] g ω) : Rows g X := by
  refine ⟨?_,h⟩
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable,
    integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable]
  constructor
  · filter_upwards [h] with ω hw
    apply ((memLp_two_iff_integrable_sq (Lp.memLp (X ω)).aestronglyMeasurable).mp
      (Lp.memLp (X ω))).congr
    filter_upwards [hw] with x hx
    exact congrArg (fun u : ℝ => u^2) hx
  apply ((memLp_two_iff_integrable_sq_norm (Lp.memLp X).aestronglyMeasurable).mp (Lp.memLp X)).congr
  filter_upwards [h] with ω hw
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hw] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.inner_apply,hx,sq]; rfl

/-- Use the time-zero identity for heat flow at the closed right endpoint. -/
def pointDrift (G : SolutionField Ω) (s r : ℝ≥0) (ω : Ω) (x : ℝ) :=
  ∫ q in Ioc (s:ℝ) (r:ℝ), heatAverage (G q.toNNReal ω) (r-q) x

private def heatSlice (G : SolutionField Ω) (T r : ℝ≥0) (q : ℝ) (ω : Ω) (x : ℝ) :=
  heatAverage (G (min q.toNNReal T) ω) ((r-q.toNNReal : ℝ≥0) : ℝ) x

private theorem measurable_slice (hp : PredictableField F G) (T r : ℝ≥0) :
    Measurable (fun z : ℝ × Ω × ℝ => heatSlice G T r z.1 z.2.1 z.2.2) := by
  have hm : Measurable (fun z : (ℝ × Ω × ℝ) × ℝ =>
      heatKernel 1 z.2 * G (min z.1.1.toNNReal T) z.1.2.1
        (z.1.2.2 - √((r-z.1.1.toNNReal : ℝ≥0) : ℝ) * z.2)) := by
    refine ((continuous_heatKernel zero_lt_one).measurable.comp measurable_snd).mul
      ((measurable_field hp).comp (f := fun z : (ℝ × Ω × ℝ) × ℝ =>
        (min z.1.1.toNNReal T,z.1.2.1,z.1.2.2 - √((r-z.1.1.toNNReal : ℝ≥0) : ℝ) * z.2)) ?_)
    fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem SecondBound.state_measurable (h : SecondBound P G T M κ) (hp : PredictableField F G)
    (ha : 0 < a) (hk : 2*κ < a) : StronglyMeasurable (h.state hp ha hk) := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial ha
  apply Rows.stronglyMeasurable (fun q => (h.state_rows hp ha hk q).1)
  exact (measurable_field hp).comp
    ((measurable_fst.min measurable_const).prodMk measurable_snd)

private theorem heatSlice_rows (h : SecondBound P G T M κ) (hp : PredictableField F G)
    (ha : 0 < a) (hk : 2*κ < a) (r : ℝ≥0) (q : ℝ) :
    Rows (heatSlice G T r q) (driftAt ha.le (h.state hp ha hk) r q) := by
  refine rows_of_agrees ((measurable_slice hp T r).comp (measurable_const.prodMk measurable_id)) ?_
  filter_upwards [(heatOp ha.le (r-q.toNNReal).property).coeFn_compLpL
    (h.state hp ha hk q.toNNReal),(h.state_rows hp ha hk q.toNNReal).1.agrees] with ω he hw
  unfold driftAt evolve
  rw [he]
  exact heatOp_row ha.le _ _ hw

theorem SecondBound.drift_measurable (h : SecondBound P G T M κ) (hp : PredictableField F G)
    (ha : 0 < a) (hk : 2*κ < a) (r : ℝ≥0) :
    StronglyMeasurable (driftAt ha.le (h.state hp ha hk) r) := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial ha
  exact Rows.stronglyMeasurable (heatSlice_rows h hp ha hk r) (measurable_slice hp T r)

theorem SecondBound.drift_mem (h : SecondBound P G T M κ) (hp : PredictableField F G)
    (ha : 0 < a) (hk : 2*κ < a) (s r : ℝ≥0) :
    MemLp (driftAt ha.le (h.state hp ha hk) r) 2 (volume.restrict (Ioc (s:ℝ) (r:ℝ))) := by
  apply MemLp.of_bound (h.drift_measurable hp ha hk r).aestronglyMeasurable
    (√(exp (a^2*r/2)) * √(∫ x, majorant M κ x ∂spatialMeasure a))
  filter_upwards [] with q
  let t := r-q.toNNReal
  have ht : (t:ℝ) ≤ r := NNReal.coe_le_coe.mpr tsub_le_self
  have hop : ‖heatOp ha.le t.property‖ ≤ √(exp (a^2*(t:ℝ)/2)) :=
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  refine ((heatOp ha.le t.property).norm_compLp_le (h.state hp ha hk q.toNNReal)).trans ?_
  refine mul_le_mul (hop.trans (Real.sqrt_le_sqrt (exp_le_exp.mpr ?_))) ?_
    (norm_nonneg _) (Real.sqrt_nonneg _)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (sq_nonneg _)) (by norm_num)
  · exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt (h.state_rows hp ha hk q.toNNReal).2)

theorem SecondBound.drift_integrable (h : SecondBound P G T M κ) (hp : PredictableField F G)
    (ha : 0 < a) (hk : 2*κ < a) (s r : ℝ≥0) :
    IntegrableOn (driftAt ha.le (h.state hp ha hk) r) (Ioc (s:ℝ) (r:ℝ)) :=
  (h.drift_mem hp ha hk s r).integrable (by norm_num)

/-- The pointwise time integral exists almost everywhere and represents
the Bochner integral, without any common event across terminal times. -/
theorem SecondBound.drift_rows (h : SecondBound P G T M κ) (hp : PredictableField F G)
    (ha : 0 < a) (hk : 2*κ < a) (s : ℝ≥0) (hr : r ≤ T) :
    (∀ᵐ z ∂P.prod (spatialMeasure a), IntegrableOn
      (fun q : ℝ => heatAverage (G q.toNNReal z.1) (r-q) z.2) (Ioc (s:ℝ) (r:ℝ))) ∧
    Rows (pointDrift G s r) (drift ha.le (h.state hp ha hk) s r) := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial ha
  obtain ⟨hi,hx⟩ := Rows.integral (heatSlice_rows h hp ha hk r)
    (measurable_slice hp T r) (h.drift_mem hp ha hk s r)
  have he (ω : Ω) (x : ℝ) : (fun q => heatSlice G T r q ω x)
      =ᵐ[volume.restrict (Ioc (s:ℝ) (r:ℝ))]
      (fun q => heatAverage (G q.toNNReal ω) (r-q) x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    have hq0 := s.property.trans hq.1.le
    have hqr : q.toNNReal ≤ r := by
      rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ hq0]
      exact hq.2
    rw [heatSlice,min_eq_left (hqr.trans hr),NNReal.coe_sub hqr,Real.coe_toNNReal _ hq0]
  refine ⟨hi.mono fun z hz => hz.congr (he z.1 z.2),?_⟩
  have e : (fun ω x => ∫ q in Ioc (s:ℝ) (r:ℝ), heatSlice G T r q ω x) =
      pointDrift G s r := funext fun ω => funext fun x => integral_congr_ae (he ω x)
  rw [← e]
  exact hx

end SheTheorem.WeightedConvolution
