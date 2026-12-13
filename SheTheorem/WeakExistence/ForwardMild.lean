module
public import SheTheorem.WeakExistence.ForwardDrift

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw.Forward
open Picard WeightedConvolution HilbertIntegral
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {Y : Ω → FieldPath}
    {b σ : Coefficient} {f : CTem} {T r : ℝ≥0} {M : ℝ} {G B : SolutionField Ω}

theorem initial_eq (f : CTem) (r : ℝ≥0) (x : ℝ) :
    initial f r x = heatAverage f r x := by
  rcases (show 0 ≤ r from bot_le).eq_or_lt with hr|hr
  · subst r; simp
  rw [initial,ite_eq_right hr.ne',heatAverage_eq_sub _ (show (0:ℝ) < r from hr)]

omit m in
theorem drift_eq {x : ℝ} {ω : Ω} (hi : Integrable (integrand r x G ω) volume) :
    driftValue r x G ω = pointDrift G 0 r ω x := by
  rw [Measure.volume_eq_prod ℝ ℝ] at hi
  rw [driftValue,Measure.volume_eq_prod ℝ ℝ,integral_prod _ hi,pointDrift,
    NNReal.coe_zero,integral_Ioc_eq_integral_Ioo,← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [] with q
  by_cases hq : q ∈ Ioo (0:ℝ) r
  · rw [indicator_of_mem hq,heatAverage_eq_sub _ (sub_pos.mpr hq.2)]
    simp only [integrand,convolutionKernel,show 0 < q ∧ q < (r:ℝ) from hq,and_self,ite_true]
  rw [indicator_of_notMem hq]
  simp only [integrand,convolutionKernel,show ¬ (0 < q ∧ q < (r:ℝ)) from hq,ite_false,zero_mul,integral_zero]

theorem point_meas (hg : PredictableField F G) (r : ℝ≥0) :
    Measurable (Function.uncurry (pointDrift G 0 r)) := by
  have hm : Measurable (fun z : ((Ω × ℝ) × ℝ) × ℝ =>
      heatKernel 1 z.2 * G z.1.2.toNNReal z.1.1.1 (z.1.1.2 - √((r:ℝ)-z.1.2) * z.2)) := by
    refine ((continuous_heatKernel zero_lt_one).measurable.comp measurable_snd).mul
      ((measurable_field hg).comp (f:=fun z : ((Ω × ℝ) × ℝ) × ℝ =>
        (z.1.2.toNNReal,z.1.1.1,z.1.1.2 - √((r:ℝ)-z.1.2) * z.2)) ?_)
    fun_prop
  exact ((hm.stronglyMeasurable.integral_prod_right' (ν:=volume)).integral_prod_right'
    (ν:=volume.restrict (Ioc ((0:ℝ≥0):ℝ) r))).measurable

theorem local_mild (hu : PredictableField F (readPath Y)) (hb : Measurable b)
    (hp : PredictableField F (applyField σ (readPath Y)))
    (hm : FieldMild b σ W f T (readPath Y)) (hr : r ≤ T) :
    LocalMildAt W hp f (applyField b (readPath Y)) (readPath Y) r := by
  let G := applyField b (readPath Y)
  let v (ω : Ω) (x : ℝ) := readPath Y r ω x - (initial f r x + pointDrift G 0 r ω x)
  have mv : Measurable (Function.uncurry v) :=
    ((measurable_field hu).comp (measurable_const.prodMk measurable_id)).sub
      (((measurable_initial f).comp (measurable_const.prodMk measurable_snd)).add
        (point_meas (predictable_apply hb hu) r))
  apply LocalMildAt.of_fixed mv
  · filter_upwards [] with x
    obtain ⟨hi,d,he⟩ := hm.choose_spec (⟨r,hr⟩,x)
    refine ⟨d,?_⟩
    filter_upwards [hi,he] with ω hi' hω
    change readPath Y r ω x = initial f r x + (driftValue r x G ω + stochasticConvolution W hp d ω) at hω
    unfold v
    rw [hω,drift_eq hi']
    ring
  intro n
  filter_upwards [] with ω
  filter_upwards [] with x
  unfold v
  rw [initial_eq]
  ring

def remainder (Y : Ω → FieldPath) (b : Coefficient) (f : CTem)
    (ψ : SmoothTest) (r : ℝ≥0) (ω : Ω) :=
  spacePair (Y ω r) ψ.val - (spacePair (CTem.heat r f) ψ.val +
    D (applyField b (readPath Y)) ψ r ω)

theorem remainder_meas (hu : PredictableField F (readPath Y)) (hb : Measurable b)
    (f : CTem) (ψ : SmoothTest) :
    Measurable (fun p : ℝ × Ω => remainder Y b f ψ p.1.toNNReal p.2) := by
  have m₁ : Measurable (fun p : (ℝ × Ω) × ℝ => Y p.1.2 p.1.1.toNNReal p.2 * ψ p.2) :=
    ((measurable_field hu).comp ((measurable_real_toNNReal.comp measurable_fst.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd))).mul (ψ.smooth.continuous.measurable.comp measurable_snd)
  have m₂ : Measurable (fun z : ℝ × Ω => spacePair (CTem.heat z.1.toNNReal f) ψ.val) := (CTem.continuous_pair_heat f ψ.smooth.continuous ψ.compact).measurable.comp
    (measurable_real_toNNReal.comp measurable_fst)
  have m₃ : Measurable (fun p : (ℝ × Ω) × Plane => row (applyField b (readPath Y)) p.1.2 p.2 *
      pulse ψ p.1.1.toNNReal p.2.1 p.2.2) :=
    ((measurable_field (predictable_apply hb hu)).comp
      ((measurable_real_toNNReal.comp measurable_snd.fst).prodMk
        (measurable_fst.snd.prodMk measurable_snd.snd))).mul
      (pulse_meas ψ measurable_snd.fst measurable_snd.snd
        (measurable_coe_nnreal_real.comp (measurable_real_toNNReal.comp measurable_fst.fst)))
  exact (m₁.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable.sub
    (m₂.add (m₃.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable)

end SheTheorem.JointLaw.Forward
