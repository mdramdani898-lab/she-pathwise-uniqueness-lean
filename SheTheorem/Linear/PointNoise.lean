module
public import SheTheorem.Linear.PointDrift
public import SheTheorem.LocalWalshEnergy

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear.Point
open WeightedConvolution

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a δ : ℝ}
    (D : Data P F s t a) (Y : Trial P F s t a) (L : Probe a)

def input : SolutionField Ω :=
  fun q ω z => L.k z * D.β.mul Y q ω z

omit [IsProbabilityMeasure P] in
theorem input_pred : PredictableField F (input D Y L) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact (L.cont.measurable.comp measurable_snd).mul (D.β.predictable Y)

/-- A fixed spatial probe on the entire time block. No moment at a fixed spatial
coordinate, no fourth moment and no pointwise regularity of β is required. -/
theorem input_mem :
    MemLp (zeroExtendField (timeWindow s t (input D Y L))) 2 (noiseMeasure P) := by
  have h := input_pred D Y L
  have hm := (h.timeWindow s t).measurable_zeroExtend
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable,
    ← lintegral_ofReal_ne_top_iff_integrable (hm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _),
    noiseMeasure,lintegral_prod _ (hm.pow_const 2).ennreal_ofReal.aemeasurable]
  obtain ⟨C,hC,hk⟩ := L.bound
  obtain ⟨B,hB⟩ := Y.bounded
  let M := ENNReal.ofReal (C^2) * ENNReal.ofReal ((D.β.K:ℝ)^2 * B)
  let I := Ioc (s:ℝ) (t:ℝ)
  have hi : (∫⁻ q, I.indicator (fun _ => M) q) ≠ ∞ := by
    rw [lintegral_indicator measurableSet_Ioc,lintegral_const,Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      measure_Ioc_lt_top.ne
  refine ne_top_of_le_ne_top hi (lintegral_mono fun q => ?_)
  have he : q.toNNReal ∈ Ioc s t ↔ q ∈ I := by
    simp only [I,mem_Ioc,Real.lt_toNNReal_iff_coe_lt,Real.toNNReal_le_iff_le_coe]
  by_cases hq : q ∈ I
  · have hqr := he.mpr hq
    have hq0 := s.property.trans hq.1.le
    rw [indicator_of_mem hq]
    refine le_trans (b := ENNReal.ofReal (C^2) * moment P (D.β.mul Y) a q) ?_
      (mul_le_mul_right ((D.β.moment_le Y D.positive hqr).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hB _ (Ioc_subset_Icc_self hqr)) (sq_nonneg _)))) _)
    have hp := ((hm.pow_const 2).ennreal_ofReal.comp
      ((measurable_const (a := q)).prodMk measurable_id'))
    unfold moment
    erw [lintegral_prod _ hp.aemeasurable,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    simp only [Function.comp_apply,zeroExtendField,ite_eq_left hq0,timeWindow,ite_eq_left hqr,
      input,mul_pow,ENNReal.ofReal_mul (sq_nonneg _),← mul_assoc]
    apply mul_le_mul_left
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    have hw := norm_stabilityWeight_le D.positive.le z
    rw [Real.norm_of_nonneg (stabilityWeight_pos _ _).le] at hw
    apply ENNReal.ofReal_le_ofReal
    have hd := pow_le_pow_left₀ (norm_nonneg _) (hk z) 2
    rw [Real.norm_eq_abs,sq_abs,mul_pow] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (by
      rw [sq]; exact mul_le_of_le_one_left (stabilityWeight_pos _ _).le hw) (sq_nonneg _))
  · rw [indicator_of_notMem hq]
    simp [timeWindow,zeroExtendField,he.not.mpr hq]

/-- The actual K^δ in (33) on (s,t], using the original noise coordinate y. -/
def kernel (ε : ℝ≥0) := Smooth.field ε (timeWindow s t (input D Y L))

variable (ε : ℝ≥0)
omit [IsProbabilityMeasure P] in
theorem kernel_pred : PredictableField F (kernel D Y L ε) :=
  Smooth.pred ε ((input_pred D Y L).timeWindow s t)

theorem kernel_mem : MemLp (zeroExtendField (kernel D Y L ε)) 2 (noiseMeasure P) :=
  Smooth.mem ε ((input_pred D Y L).timeWindow s t) (input_mem D Y L)

omit [IsProbabilityMeasure P] in
theorem kernel_formula (hd : 0 < δ) (x : ℝ) (he : 0 < ε) (hr : r ∈ Ioc s t)
    (ω : Ω) (y : ℝ) :
    kernel D Y (heat D.positive hd x) ε r ω y =
      ∫ z, heatKernel δ (x-z) * (D.β.field r ω z * Y.field r ω z * heatKernel ε (z-y)) := by
  rw [kernel,Smooth.field,heatAverage_eq_sub _ (show (0:ℝ) < ε from he)]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [timeWindow,ite_eq_left hr,input,heat,Multiplier.mul]
  rw [show y-z = -(z-y) by ring,heatKernel_neg]
  ring

omit [IsProbabilityMeasure P] in
theorem kernel_window :
    timeWindow s t (kernel D Y L ε) = kernel D Y L ε := by
  rw [kernel,Smooth.window]
  congr 1
  funext q ω z
  by_cases h : q ∈ Ioc s t <;> simp [timeWindow,h]

theorem compensated [F.IsComplete P] (W : WhiteNoise P F) :
    ∃ N : ℝ≥0 → Ω → ℝ, Martingale N F P ∧
      (∀ q, N q =ᵐ[P] (integralUpTo W (kernel_pred D Y L ε) (kernel_mem D Y L ε) q : Ω → ℝ)) ∧
      (∀ ω, Continuous (fun q => N q ω)) ∧
      Martingale (compensatedSquare (kernel D Y L ε) N) F P :=
  exists_continuous_compensated W _ _

end SheTheorem.Linear.Point
