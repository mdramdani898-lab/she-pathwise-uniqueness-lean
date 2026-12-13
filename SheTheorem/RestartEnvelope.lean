module
public import SheTheorem.BochnerRows
public import SheTheorem.WeightedStoppedConvolution

@[expose] public section
open MeasureTheory Set Filter Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.WeightedConvolution
open HilbertIntegral
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {G B : SolutionField Ω} {s r T : ℝ≥0} {a κ M : ℝ}

theorem finite_spatial (ha : 0 < a) : IsFiniteMeasure (spatialMeasure a) := by
  have hi : Integrable (stabilityWeight a) := by
    apply (integrable_exp_neg_abs ha).mono' (continuous_stabilityWeight a).aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_pos (stabilityWeight_pos _ _)]
    exact stabilityWeight_le ha.le x
  constructor
  rw [spatialMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun x => (stabilityWeight_pos _ x).le)]
  exact ENNReal.ofReal_lt_top

/-- The sum of the two pointwise L² norms, with no uniform pathwise bound. -/
def RestartEnvelope (P : Measure Ω) (G B : SolutionField Ω) (T : ℝ≥0) (M κ : ℝ) : Prop :=
  ∀ q ≤ T, ∀ x, ∃ hg : MemLp (fun ω => G q ω x) 2 P,
    ∃ hb : MemLp (fun ω => B q ω x) 2 P,
      ‖hg.toLp _‖ + ‖hb.toLp _‖ ≤ M * exp (κ * |x|)

def SecondBound (P : Measure Ω) (G : SolutionField Ω) (T : ℝ≥0) (M κ : ℝ) : Prop :=
  ∀ q ≤ T, ∀ x, Integrable (fun ω => G q ω x ^ 2) P ∧
    (∫ ω, G q ω x ^ 2 ∂P) ≤ M^2 * exp (2*κ * |x|)

omit [IsProbabilityMeasure P] in
private theorem norm_second {f : Ω → ℝ} (hf : MemLp f 2 P) {x : ℝ}
    (h : ‖hf.toLp _‖ ≤ M * exp (κ * |x|)) :
    Integrable (fun ω => f ω ^ 2) P ∧ (∫ ω, f ω ^ 2 ∂P) ≤ M^2 * exp (2*κ * |x|) := by
  refine ⟨(memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf,?_⟩
  have he : ‖hf.toLp _‖^2 = ∫ ω, f ω^2 ∂P := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with ω hw
    rw [hw]; simp [sq]
  rw [← he,mul_assoc 2,two_mul,Real.exp_add,← sq,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

omit [IsProbabilityMeasure P] in
theorem RestartEnvelope.second (h : RestartEnvelope P G B T M κ) :
    SecondBound P G T M κ ∧ SecondBound P B T M κ := by
  constructor <;> intro q hq x <;> obtain ⟨hg,hb,he⟩ := h q hq x
  · exact norm_second hg ((le_add_of_nonneg_right (norm_nonneg _)).trans he)
  · exact norm_second hb ((le_add_of_nonneg_left (norm_nonneg _)).trans he)

theorem SecondBound.input (h : SecondBound P B T M κ) (hp : PredictableField F B)
    (ha : 0 ≤ a) (hk : 2*κ < a) (hs : s ≤ r) (hr : r ≤ T) : FiniteInput P B s r a :=
  finiteInput_of_exponential hp ha hs (sq_nonneg M) hk
    (fun q hq => h q (hq.2.le.trans hr))

def majorant (M κ : ℝ) (x : ℝ) := M^2 * exp (2*κ * |x|)

theorem integrable_majorant (ha : 0 ≤ a) (hk : 2*κ < a) :
    Integrable (majorant M κ) (spatialMeasure a) := by
  rw [spatial_integrable_iff]
  apply ((integrable_exp_neg_abs (sub_pos.mpr hk)).const_mul (M^2)).mono'
    ((continuous_stabilityWeight a).aestronglyMeasurable.mul (by unfold majorant; fun_prop))
  filter_upwards [] with x
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (stabilityWeight_pos a x).le (show 0 ≤ majorant M κ x by unfold majorant; positivity))]
  refine (mul_le_mul_of_nonneg_right (stabilityWeight_le ha x)
    (show 0 ≤ majorant M κ x by unfold majorant; positivity)).trans ?_
  unfold majorant
  rw [mul_left_comm,← exp_add,show -a * |x| + 2*κ * |x| = -(a-2*κ)*|x| by ring]

theorem measurable_field (hp : PredictableField F G) :
    Measurable (fun z : ℝ≥0 × Ω × ℝ => G z.1 z.2.1 z.2.2) :=
  hp.comp (((measurable_fst.prodMk measurable_snd.fst).mono le_rfl
    (predictable_le_ambient F)).prodMk measurable_snd.snd)

/-- Fixed-time spatial L² class and a uniform second moment. -/
theorem SecondBound.rows (h : SecondBound P G T M κ) (hp : PredictableField F G)
    (ha : 0 < a) (hk : 2*κ < a) (q : ℝ≥0) (hq : q ≤ T) :
    ∃ X : State P a, Rows (G q) X ∧ ‖X‖^2 ≤ ∫ x, majorant M κ x ∂spatialMeasure a := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial ha
  have hm : Measurable (Function.uncurry (G q)) :=
    (measurable_field hp).comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (fun z : Ω × ℝ => G q z.1 z.2 ^ 2) (P.prod (spatialMeasure a)) := by
    apply (integrable_prod_iff' (hm.pow_const 2).aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun x => (h q hq x).1,?_⟩
    apply (integrable_majorant (M := M) ha.le hk).mono'
      (((hm.pow_const 2).stronglyMeasurable.norm.integral_prod_left' (μ := P)).aestronglyMeasurable)
    filter_upwards [] with x
    simp only [Real.norm_eq_abs,abs_pow,sq_abs,Function.uncurry]
    rw [abs_of_nonneg (integral_nonneg (fun ω => sq_nonneg (G q ω x)))]
    exact (h q hq x).2
  obtain ⟨X,hX⟩ := exists_rows (μ := P) (δ := spatialMeasure a) (f := G q) hm (by
    erw [← lintegral_prod _ (hm.pow_const 2).ennreal_ofReal.aemeasurable]
    exact (lintegral_ofReal_ne_top_iff_integrable (hm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _)).mpr hi)
  refine ⟨X,hX,?_⟩
  rw [hX.norm,integral_prod_symm _ hi]
  exact integral_mono hi.integral_prod_right (integrable_majorant ha.le hk) fun x => (h q hq x).2

/-- The extension beyond T is constant. It never enters a window ending by T. -/
def SecondBound.state (h : SecondBound P G T M κ) (hp : PredictableField F G)
    (ha : 0 < a) (hk : 2*κ < a) (q : ℝ≥0) : State P a :=
  (h.rows hp ha hk (min q T) (min_le_right _ _)).choose

theorem SecondBound.state_rows (h : SecondBound P G T M κ) (hp : PredictableField F G)
    (ha : 0 < a) (hk : 2*κ < a) (q : ℝ≥0) :
    Rows (G (min q T)) (h.state hp ha hk q) ∧
      ‖h.state hp ha hk q‖^2 ≤ ∫ x, majorant M κ x ∂spatialMeasure a :=
  (h.rows hp ha hk (min q T) (min_le_right _ _)).choose_spec

end SheTheorem.WeightedConvolution
