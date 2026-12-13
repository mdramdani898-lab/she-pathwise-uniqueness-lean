module
public import SheTheorem.Linear.PositiveRows

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear.Ito
open WeightedConvolution HilbertIntegral Point

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a : ℝ} {δ ε : ℝ≥0}
    {D : Data P F s t a} {Y : Trial P F s t a} {W : WhiteNoise P F}


abbrev times (P : Measure Ω) (s r : ℝ≥0) := (clock s r).prod P
abbrev joint (P : Measure Ω) (a : ℝ) (s r : ℝ≥0) := (times P s r).prod (spatialMeasure a)
abbrev large (P : Measure Ω) (a : ℝ) (s r : ℝ≥0) :=
  ((volume : Measure ℝ).prod (times P s r)).prod (spatialMeasure a)

def rows (G : SolutionField Ω) (z : ℝ × Ω) := G z.1.toNNReal z.2

omit [IsProbabilityMeasure P] in
theorem rows_m {G : SolutionField Ω} (h : PredictableField F G) :
    Measurable (Function.uncurry (rows G)) :=
  (measurable_field h).comp (((measurable_real_toNNReal.comp measurable_fst.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd)))

omit [IsProbabilityMeasure P] in
theorem at_m {G : SolutionField Ω} (h : PredictableField F G) (r : ℝ≥0) :
    Measurable (Function.uncurry (G r)) :=
  (measurable_field h).comp (measurable_const.prodMk measurable_id')

omit [IsProbabilityMeasure P] in
theorem at_mem (Y : Trial P F s t a) (hr : r ∈ Ioc s t) :
    MemLp (Function.uncurry (Y.field r)) 2 (P.prod (spatialMeasure a)) :=
  (rows_of_agrees (at_m Y.pred r) (Y.repr r hr)).square

theorem rows_mem (Y : Trial P F s t a) (ha : 0 < a) (hr : r ≤ t) :
    MemLp (Function.uncurry (rows Y.field)) 2 (joint P a s r) := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial ha
  have hm : Measurable (fun p : ℝ × Ω × ℝ => Y.field p.1.toNNReal p.2.1 p.2.2) :=
    (measurable_field Y.pred).comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have he (q : ℝ) (hq : q ∈ Ioc (s:ℝ) r) := rows_of_agrees (at_m Y.pred q.toNNReal)
    (Y.repr _ ⟨(clock_mem hq).1,(clock_mem hq).2.trans hr⟩)
  rw [memLp_two_iff_integrable_sq (rows_m Y.pred).aestronglyMeasurable]
  apply ((measurePreserving_prodAssoc (clock s r) P (spatialMeasure a)).integrable_comp_emb
    MeasurableEquiv.prodAssoc.measurableEmbedding (g := fun p : ℝ × Ω × ℝ =>
      Y.field p.1.toNNReal p.2.1 p.2.2 ^2)).mpr
  rw [integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq using sq_int (he q hq).square
  obtain ⟨B,hB⟩ := Y.bounded
  refine (integrable_const B).mono' ((hm.pow_const 2).stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  erw [← (he q hq).norm,Real.norm_of_nonneg (sq_nonneg _)]
  exact hB _ ⟨(clock_mem hq).1.le,(clock_mem hq).2.trans hr⟩

theorem forcing_mem (D : Data P F s t a) (hr : r ≤ t) :
    MemLp (Function.uncurry (rows D.forcing)) 2 (joint P a s r) := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial D.positive
  rw [memLp_two_iff_integrable_sq (rows_m D.pred).aestronglyMeasurable]
  exact ((measurePreserving_prodAssoc (clock s r) P (spatialMeasure a)).integrable_comp_emb
    MeasurableEquiv.prodAssoc.measurableEmbedding).mpr (sq_int (force_mem D hr))

def raw (D : Data P F s t a) (Y : Trial P F s t a) (ε : ℝ≥0) (z : ℝ × ℝ × Ω) (x : ℝ) :=
  rows (D.β.mul Y) z.2 x * heatKernel ε (x-z.1)

omit [IsProbabilityMeasure P] in
theorem raw_m (D : Data P F s t a) (Y : Trial P F s t a) (he : 0 < ε) :
    Measurable (Function.uncurry (raw D Y ε)) :=
  ((rows_m (D.β.predictable Y)).comp (measurable_fst.snd.prodMk measurable_snd)).mul
    ((continuous_heatKernel (show (0:ℝ) < ε from he)).measurable.comp
      (measurable_snd.sub measurable_fst.fst))

theorem raw_mem (D : Data P F s t a) (Y : Trial P F s t a) (he : 0 < ε) (hr : r ≤ t) :
    MemLp (Function.uncurry (raw D Y ε)) 2 (large P a s r) := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial D.positive
  have hi := rows_mem Y D.positive hr
  have hb : MemLp (Function.uncurry (rows (D.β.mul Y))) 2 (joint P a s r) := by
    refine hi.of_le_mul (c := (D.β.K : ℝ)) (rows_m (D.β.predictable Y)).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc))] with z hz
    simp only [Function.uncurry,rows,Multiplier.mul,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (D.β.bound _ ⟨(clock_mem hz).1,(clock_mem hz).2.trans hr⟩ _ _)
      (abs_nonneg _)
  let g (p : ℝ × (ℝ × Ω) × ℝ) := (raw D Y ε (p.1,p.2.1) p.2.2)^2
  have hm : Measurable g := ((raw_m D Y he).pow_const 2).comp
    MeasurableEquiv.prodAssoc.symm.measurable
  rw [memLp_two_iff_integrable_sq (raw_m D Y he).aestronglyMeasurable]
  apply ((measurePreserving_prodAssoc (volume : Measure ℝ) (times P s r) (spatialMeasure a)).integrable_comp_emb
    MeasurableEquiv.prodAssoc.measurableEmbedding (g := g)).mpr
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  constructor
  · filter_upwards [] with z
    simp only [g,raw,mul_pow]
    exact (sq_int (memLp_two_heatKernel_sub (show (0:ℝ) < ε from he) z.2)).const_mul _
  apply ((sq_int hb).mul_const (heatKernel (2 * ε) 0)).congr
  filter_upwards [] with z
  simp only [g,Real.norm_of_nonneg (sq_nonneg _)]
  simp only [raw,mul_pow,integral_const_mul,
    integral_sq_heatKernel_sub (show (0:ℝ) < ε from he)]
  rfl

end SheTheorem.Linear.Ito
