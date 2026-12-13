module
public import SheTheorem.ContinuedMildVersion

@[expose] public section
open MeasureTheory Set Filter Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear
open WeightedConvolution HilbertIntegral

/-- The multiplier is predictable on the open-left block. Its extension
off the block is immaterial. K is deterministic and β may have either sign. -/
structure Multiplier {Ω : Type*} {m : MeasurableSpace Ω}
    (F : Filtration ℝ≥0 m) (s t : ℝ≥0) where
  field : SolutionField Ω
  pred : PredictableField F field
  K : ℝ≥0
  bound : ∀ q ∈ Ioc s t, ∀ ω x, |field q ω x| ≤ K

/-- Equation (4). ξ is an F_s-measurable Hilbert random variable. For G
the Hilbert sections only need to represent the field at a.e. time. -/
structure Data {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (s t : ℝ≥0) (a : ℝ) where
  positive : 0 < a
  initial : State P a
  past : AEStronglyMeasurable[F s] initial P
  forcing : SolutionField Ω
  pred : PredictableField F forcing
  rows : ℝ≥0 → State P a
  repr : ∀ᵐ q ∂volume.restrict (Ioc (s:ℝ) (t:ℝ)), Represents (rows q.toNNReal) (forcing q.toNNReal)
  energy : MemLp (fun q : ℝ => rows q.toNNReal) 2 (volume.restrict (Ioc (s:ℝ) (t:ℝ)))
  β : Multiplier F s t

/-- Representatives of the space in Lemma 2.20. Equality is tested on
`state` at every fixed time, never modulo time-null sets. At s the state
is specified separately, as required by the shifted filtration. -/
structure Trial {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (s t : ℝ≥0) (a : ℝ) where
  field : SolutionField Ω
  pred : PredictableField F field
  state : ℝ≥0 → State P a
  past : AEStronglyMeasurable[F s] (state s) P
  repr : ∀ q ∈ Ioc s t, Represents (state q) (field q)
  bounded : ∃ C : ℝ, ∀ q ∈ Icc s t, ‖state q‖ ^ 2 ≤ C

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a : ℝ}

def Trial.diff (Y Z : Trial P F s t a) : Trial P F s t a where
  field := fun q ω x => Y.field q ω x - Z.field q ω x
  pred := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact Measurable.sub Y.pred Z.pred
  state q := Y.state q - Z.state q
  past := (Y.past.sub Z.past).congr (Lp.coeFn_sub _ _).symm
  repr := by
    intro q hq
    filter_upwards [Y.repr q hq,Z.repr q hq,Lp.coeFn_sub (Y.state q) (Z.state q)] with ω hy hz hω
    rw [hω,Pi.sub_apply]
    exact (Lp.coeFn_sub _ _).trans (hy.sub hz)
  bounded := by
    obtain ⟨A,hA⟩ := Y.bounded
    obtain ⟨B,hB⟩ := Z.bounded
    refine ⟨2*(A+B),fun q hq => ?_⟩
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    nlinarith [hA q hq,hB q hq,sq_nonneg (‖Y.state q‖ - ‖Z.state q‖)]

def Multiplier.mul (β : Multiplier F s t) (Y : Trial P F s t a) : SolutionField Ω :=
  fun q ω x => β.field q ω x * Y.field q ω x

theorem Multiplier.predictable (β : Multiplier F s t) (Y : Trial P F s t a) :
    PredictableField F (β.mul Y) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact Measurable.mul β.pred Y.pred

variable [IsProbabilityMeasure P]

theorem Trial.moment_eq (Y : Trial P F s t a) (ha : 0 < a)
    {q : ℝ} (hq : q.toNNReal ∈ Ioc s t) :
    moment P Y.field a q = ENNReal.ofReal (‖Y.state q.toNNReal‖^2) := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial ha
  have hm : Measurable (Function.uncurry (Y.field q.toNNReal)) :=
    (measurable_field Y.pred).comp (measurable_const.prodMk measurable_id)
  have hx := rows_of_agrees hm (Y.repr _ hq)
  erw [hx.norm,ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq hx.square.aestronglyMeasurable).mp hx.square)
      (Eventually.of_forall fun _ => sq_nonneg _),
    lintegral_prod _ (hm.pow_const 2).ennreal_ofReal.aemeasurable]
  unfold moment
  apply lintegral_congr_ae
  filter_upwards [] with ω
  have hm' : Measurable (Y.field q.toNNReal ω) := hm.comp (measurable_const (a := ω) |>.prodMk measurable_id)
  erw [spatialMeasure,lintegral_withDensity_eq_lintegral_mul _
    (continuous_stabilityWeight a).measurable.ennreal_ofReal (hm'.pow_const 2).ennreal_ofReal]
  rfl

theorem Multiplier.moment_le (β : Multiplier F s t) (Y : Trial P F s t a)
    (ha : 0 < a) {q : ℝ} (hq : q.toNNReal ∈ Ioc s t) :
    moment P (β.mul Y) a q ≤ ENNReal.ofReal ((β.K:ℝ)^2 * ‖Y.state q.toNNReal‖^2) := by
  rw [ENNReal.ofReal_mul (sq_nonneg _),← Y.moment_eq ha hq]
  unfold moment
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [mul_left_comm,← ENNReal.ofReal_mul (sq_nonneg _)]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  unfold mul
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((β.bound _ hq ω x).trans (le_abs_self _)))
    (sq_nonneg _)

theorem of_lag {q : ℝ} (hr : r ≤ t) (hq : q ∈ Ioo (s:ℝ) (r:ℝ)) :
    q.toNNReal ∈ Ioc s t := by
  have h0 := s.property.trans hq.1.le
  exact ⟨by rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ h0]; exact hq.1,
    Real.toNNReal_le_iff_le_coe.mpr (hq.2.le.trans hr)⟩

theorem Multiplier.finite (β : Multiplier F s t) (Y : Trial P F s t a)
    (ha : 0 < a) (hr : r ∈ Icc s t) : FiniteInput P (β.mul Y) s r a := by
  obtain ⟨C,hC⟩ := Y.bounded
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.ofReal_ne_top (r := (β.K:ℝ)^2*C))) (cost_of_moment_bound hr.1 ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
  have hm := of_lag hr.2 hq
  exact (β.moment_le Y ha hm).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (hC _ (Ioc_subset_Icc_self hm)) (sq_nonneg _)))

/-- The white-noise part T₀Y of the linear Picard map, including r=s. -/
def noise (W : WhiteNoise P F) (β : Multiplier F s t) (Y : Trial P F s t a)
    (ha : 0 < a) (hr : r ∈ Icc s t) : State P a :=
  convolution W (β.predictable Y) ha.le (β.finite Y ha hr)

@[simp] theorem noise_start (W : WhiteNoise P F) (β : Multiplier F s t)
    (Y : Trial P F s t a) (ha : 0 < a) (hs : s ≤ t) :
    noise W β Y ha (r := s) ⟨le_rfl,hs⟩ = 0 :=
  convolution_same W _ _ _

end SheTheorem.Linear
