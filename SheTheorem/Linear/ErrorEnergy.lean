module
public import SheTheorem.Linear.Comparison

@[expose] public section
open MeasureTheory Set Filter Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear
open WeightedConvolution HilbertIntegral

private theorem energy_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g d w : α → ℝ≥0∞}
    (hm : Measurable (fun x => w x * f x))
    (h : ∀ x, d x ≤ 2 * (f x + g x)) :
    (∫⁻ x, w x * d x ∂μ) ≤ 2 * ((∫⁻ x, w x * f x ∂μ) + ∫⁻ x, w x * g x ∂μ) := by
  rw [← lintegral_add_left hm,← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun x => ?_
  rw [← mul_add,mul_left_comm]
  exact mul_le_mul_right (h x) _

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a : ℝ} {A B : SolutionField Ω}

def density (A : SolutionField Ω) (a : ℝ) (q : ℝ) (ω : Ω) (x : ℝ) :=
  ENNReal.ofReal (stabilityWeight a x) * ENNReal.ofReal (A q.toNNReal ω x ^ 2)

theorem density_meas (hA : PredictableField F A) (a : ℝ) :
    Measurable (fun p : (ℝ × Ω) × ℝ => density A a p.1.1 p.1.2 p.2) :=
  ((continuous_stabilityWeight a).measurable.ennreal_ofReal.comp measurable_snd).mul
    (((measurable_field hA).comp ((measurable_real_toNNReal.comp measurable_fst.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd))).pow_const 2).ennreal_ofReal

private theorem sq_sub (x y : ℝ) :
    ENNReal.ofReal ((x-y)^2) ≤ 2 * (ENNReal.ofReal (x^2) + ENNReal.ofReal (y^2)) := by
  have hh : (x-y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x+y)]
  simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] using ENNReal.ofReal_le_ofReal hh

private theorem sub_aux {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g d : α → ℝ≥0∞} (hm : Measurable f)
    (h : ∀ x, d x ≤ 2 * (f x + g x)) :
    (∫⁻ x, d x ∂μ) ≤ 2 * ((∫⁻ x, f x ∂μ) + ∫⁻ x, g x ∂μ) := by
  rw [← lintegral_add_left hm,← lintegral_const_mul' _ _ (by norm_num)]
  exact lintegral_mono h

private theorem double_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : α → ℝ → ℝ) (w : ℝ → ℝ≥0∞)
    (hm : Measurable (fun p : α × ℝ => w p.2 * ENNReal.ofReal (f p.1 p.2 ^ 2))) :
    (∫⁻ ω, ∫⁻ y, w y * ENNReal.ofReal ((f ω y - g ω y) ^ 2) ∂volume ∂μ) ≤
    2 * ((∫⁻ ω, ∫⁻ y, w y * ENNReal.ofReal (f ω y ^ 2) ∂volume ∂μ) +
      ∫⁻ ω, ∫⁻ y, w y * ENNReal.ofReal (g ω y ^ 2) ∂volume ∂μ) := by
  refine sub_aux (hm.lintegral_prod_right' (ν := (volume : Measure ℝ))) ?_
  intro ω
  refine energy_sub (w := w) ?_ (fun y => sq_sub (f ω y) (g ω y))
  exact hm.comp (measurable_const (a := ω) |>.prodMk measurable_id)

omit [IsProbabilityMeasure P] in
theorem moment_sub (hA : PredictableField F A) (B : SolutionField Ω) (a q : ℝ) :
    moment P (subField A B) a q ≤ 2 * (moment P A a q + moment P B a q) := by
  unfold moment subField
  refine double_sub (A q.toNNReal) (B q.toNNReal)
    (fun y => ENNReal.ofReal (stabilityWeight a y)) ?_
  have hm : Measurable (fun p : Ω × ℝ => A q.toNNReal p.1 p.2) :=
    (measurable_field hA).comp (measurable_const.prodMk measurable_id)
  exact ((continuous_stabilityWeight a).measurable.ennreal_ofReal.comp measurable_snd).mul
    (hm.pow_const 2).ennreal_ofReal

omit [IsProbabilityMeasure P] in
theorem finite_sub [SFinite P] (hA : PredictableField F A) (ha : FiniteInput P A s r a)
    (hb : FiniteInput P B s r a) : FiniteInput P (subField A B) s r a := by
  have hm : Measurable (moment P A a) :=
    ((density_meas hA a).lintegral_prod_right' (ν := (volume : Measure ℝ))).lintegral_prod_right'
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ∞)
    (ENNReal.add_ne_top.mpr ⟨ha,hb⟩)) ?_
  apply energy_sub _ (moment_sub hA B a)
  exact Measurable.mul (by unfold lag; fun_prop) hm

theorem WalshAt.eq_convolution {W : WhiteNoise P F} {X : State P a}
    (hx : WalshAt W A s r X) (hA : PredictableField F A) (ha : 0 ≤ a)
    (hi : FiniteInput P A s r a) : X = convolution W hA ha hi := by
  obtain ⟨J,hJ,rfl⟩ := hx
  unfold WeightedConvolution.convolution
  apply congrArg (walsh W a)
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hJ.agrees,(heatInput_rows W hA ha hi).agrees] with z h₁ h₂
  exact Lp.ext (h₁.trans h₂.symm)

namespace Stopped
variable [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}
    {τ : Ω → WithTop ℝ≥0} {T : ℝ≥0} {b σ : Coefficient} {κ : PositiveExponent} {n : ℝ}
    (L R : Stopped W b σ τ T κ n) (ha : 0 < a) (hk : 2*κ.val < a)
    (hs : s ≤ T) (ht : t ≤ T) (h : PositiveExponent)

include ha hk ht in
theorem error_finite (Z : Trial P F s t a) (hr : r ∈ Icc s t) :
    FiniteInput P (L.errorInput R h Z) s r a := by
  let β := clipped (predSub L.predB R.predB) (predSub L.predU R.predU) h s t
  rw [L.errorInput_eq R h Z]
  have hT := hr.2.trans ht
  exact finite_sub (predSub L.predB R.predB)
    (finite_sub L.predB (L.env.second.2.input L.predB ha.le hk hr.1 hT)
      (R.env.second.2.input R.predB ha.le hk hr.1 hT)) (β.finite Z ha hr)

/-- The comparison error uses the existing convolution operator on its
original domain (7), with no additional integrability hypothesis. -/
theorem error_convolution {Z : Trial P F s t a}
    (hz : Solves W (L.comparison R ha hk hs ht h) Z) (hr : r ∈ Icc s t) :
    L.X ha hk r - R.X ha hk r - Z.state r =
      convolution W (L.pred_errorInput R h Z) ha.le (L.error_finite R ha hk ht h Z hr) :=
  (L.comparison_error R ha hk hs ht h hz hr).eq_convolution _ _ _

/-- Exact weighted second-moment estimate for the residual equation. -/
theorem error_bound {Z : Trial P F s t a}
    (hz : Solves W (L.comparison R ha hk hs ht h) Z) (hr : r ∈ Icc s t) :
    ENNReal.ofReal (‖L.X ha hk r - R.X ha hk r - Z.state r‖^2) ≤
      cost P (L.errorInput R h Z) s r a a := by
  rw [L.error_convolution R ha hk hs ht h hz hr]
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial ha
  obtain ⟨V,hV⟩ := exists_version W (L.pred_errorInput R h Z) s
  have hi := L.error_finite R ha hk ht h Z hr
  have hx := hV.convolution_rows ha.le hi
  have hm := hV.output_measurable r
  erw [hx.norm,ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq hx.square.aestronglyMeasurable).mp hx.square)
      (Eventually.of_forall fun _ => sq_nonneg _),
    lintegral_prod _ (hm.pow_const 2).ennreal_ofReal.aemeasurable,hV.output_eq ha.le hi]
  exact integrated_le (L.pred_errorInput R h Z) ha.le s r

end Stopped
end SheTheorem.Linear
