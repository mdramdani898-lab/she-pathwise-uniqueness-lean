module
public import SheTheorem.Linear.Mass

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear
open WeightedConvolution HilbertIntegral

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a : ℝ} {δ ε : ℝ≥0}
    {D : Data P F s t a} {Y : Trial P F s t a} {W : WhiteNoise P F}


/-- Dual form of the sharp weight bound, extended to unbounded signed input. -/
theorem spatialMean_heat (ha : 0 < a) (u : ℝ≥0) (f : Space a) :
    spatialMean ha (heatOp ha.le u.property |f|) ≤
      exp (a^2*(u:ℝ)/2) * spatialMean ha |f| := by
  rcases u.property.eq_or_lt with h|ht
  · have : u = 0 := NNReal.eq h.symm
    subst u
    simpa using (show spatialMean ha (heatOp ha.le le_rfl |f|) ≤ spatialMean ha |f| by
      rw [heatOp_zero])
  change (0:ℝ) < (u:ℝ) at ht
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial ha
  let F (y : ℝ) := |f y|
  have hm : Measurable F := continuous_abs.measurable.comp (Lp.stronglyMeasurable f).measurable
  have hi : Integrable F (spatialMeasure a) := ((Lp.memLp f).integrable (by norm_num)).abs
  let g (p : ℝ × ℝ) := heatKernel u (p.1-p.2) * F p.2
  have hk : Measurable (fun p : ℝ × ℝ => heatKernel u (p.1-p.2)) :=
    (continuous_heatKernel ht).measurable.comp (measurable_fst.sub measurable_snd)
  have hg : Measurable g := hk.mul (hm.comp measurable_snd)
  have hn (p : ℝ × ℝ) : 0 ≤ g p := mul_nonneg (heatKernel_nonneg _ _) (abs_nonneg _)
  have hmaj := (spatial_integrable_iff.mp hi).const_mul (exp (a^2*u/2))
  have hle (y : ℝ) : (∫ x, g (x,y) ∂spatialMeasure a) ≤
      exp (a^2*u/2) * (stabilityWeight a y * F y) := by
    rw [spatial_integral]
    simp only [g,← mul_assoc,integral_mul_const]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    simpa only [show ∀ x : ℝ, heatKernel u (y-x) = heatKernel u (x-y) from
      fun x => by rw [← heatKernel_neg u (x-y),neg_sub],mul_comm (stabilityWeight a _)] using
      integral_heatKernel_stabilityWeight_le ha.le ht y
  have hj : Integrable g ((spatialMeasure a).prod volume) := by
    apply (integrable_prod_iff' hg.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [] with y
      rw [spatial_integrable_iff]
      have h₁ := (integrable_heatKernel_sub ht y).bdd_mul
        (continuous_stabilityWeight a).aestronglyMeasurable (Eventually.of_forall (norm_stabilityWeight_le ha.le))
      refine (h₁.mul_const (F y)).congr (Eventually.of_forall fun x => ?_)
      simp only [g,show y-x = -(x-y) by ring,heatKernel_neg,mul_assoc]
    · simp only [Real.norm_of_nonneg (hn _)]
      refine hmaj.mono' hg.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
      filter_upwards [] with y
      rw [Real.norm_of_nonneg (integral_nonneg fun x => hn (x,y))]
      exact hle y
  rw [spatialMean_apply,spatialMean_apply,integral_congr_ae (show (fun y => (|f| : Space a) y) =ᵐ[spatialMeasure a] F
    from Lp.coeFn_abs f),spatial_integral a F,← integral_const_mul]
  refine le_trans (le_of_eq (b := ∫ z, g z ∂(spatialMeasure a).prod volume) ?_) ?_
  · rw [integral_prod _ hj]
    apply integral_congr_ae
    filter_upwards [heatOp_row ha.le ht.le |f| (g := F) (Lp.coeFn_abs f)] with x hx
    exact hx.trans (heatAverage_eq_sub F ht x)
  rw [integral_prod_symm _ hj]
  exact integral_mono hj.integral_prod_right hmaj hle

theorem mean_heat (ha : 0 < a) (u : ℝ≥0) (X : State P a) :
    mean P ha (evolve P ha.le u |X|) ≤ exp (a^2*(u:ℝ)/2) * expectedL1 X := by
  rw [← mean_abs ha,(mean_eq ha _).2,(mean_eq ha _).2,← integral_const_mul]
  refine integral_mono_ae (mean_eq ha _).1 ((mean_eq ha _).1.const_mul _) ?_
  filter_upwards [(heatOp ha.le u.property).coeFn_compLpL |X|,Lp.coeFn_abs X] with ω he hx
  rw [evolve,he,hx]
  exact spatialMean_heat ha u (X ω)

end SheTheorem.Linear
