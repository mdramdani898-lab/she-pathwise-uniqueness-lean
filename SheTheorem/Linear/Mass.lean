module
public import SheTheorem.Linear.Positivity

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear
open WeightedConvolution HilbertIntegral

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a : ℝ} {δ ε : ℝ≥0}
    {D : Data P F s t a} {Y : Trial P F s t a} {W : WhiteNoise P F}


def expect₂ {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] :
    Lp ℝ 2 μ →L[ℝ] ℝ := innerSL ℝ (Lp.const 2 μ (1:ℝ))

theorem expect₂_apply {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (X : Lp ℝ 2 μ) : expect₂ μ X = ∫ z, X z ∂μ := by
  change ⟪Lp.const 2 μ (1:ℝ), X⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 μ (1:ℝ)] with z hz
  simp only [Real.inner_apply,hz,Function.const_apply,one_mul]

def spatialMean (ha : 0 < a) : Space a →L[ℝ] ℝ :=
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial ha
  expect₂ (spatialMeasure a)

theorem spatialMean_apply (ha : 0 < a) (X : Space a) :
    spatialMean ha X = ∫ x, X x ∂spatialMeasure a := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial ha
  exact expect₂_apply _ X

def mean (P : Measure Ω) [IsProbabilityMeasure P] (ha : 0 < a) : State P a →L[ℝ] ℝ :=
  (expect₂ P).comp ((spatialMean ha).compLpL 2 P)

theorem mean_eq (ha : 0 < a) (X : State P a) :
    Integrable (fun ω => spatialMean ha (X ω)) P ∧
    mean P ha X = ∫ ω, spatialMean ha (X ω) ∂P := by
  have he := (spatialMean ha).coeFn_compLpL X
  exact ⟨((Lp.memLp _).integrable (by norm_num)).congr he,
    (expect₂_apply P _).trans (integral_congr_ae he)⟩

theorem mean_mono (ha : 0 < a) : Monotone (mean P ha) := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial ha
  intro X Y h
  rw [← sub_nonneg,← map_sub,(mean_eq ha _).2]
  apply integral_nonneg_of_ae
  filter_upwards [(Lp.coeFn_nonneg _).mpr (sub_nonneg.mpr h)] with ω hw
  rw [spatialMean_apply]
  exact integral_nonneg_of_ae ((Lp.coeFn_nonneg _).mpr hw)

def expectedL1 (X : State P a) := ∫ ω, ∫ x, |X ω x| ∂spatialMeasure a ∂P

theorem mean_abs (ha : 0 < a) (X : State P a) :
    mean P ha |X| = expectedL1 X := by
  rw [(mean_eq ha _).2]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_abs X] with ω hw
  rw [spatialMean_apply,hw]
  exact integral_congr_ae (Lp.coeFn_abs (X ω))

theorem mean_noise (W : WhiteNoise P F) (β : Multiplier F s t) (Y : Trial P F s t a)
    (ha : 0 < a) (hr : r ∈ Icc s t) : mean P ha (noise W β Y ha hr) = 0 := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial ha
  have h := β.predictable Y
  obtain ⟨V,hV⟩ := exists_version W h s
  have hi := β.finite Y ha hr
  have hx := hV.convolution_rows ha.le hi
  have hj := hx.square.integrable (by norm_num)
  have hd : ∀ᵐ x ∂spatialMeasure a, HeatDomain P (β.mul Y) s r x :=
    (withDensity_absolutelyContinuous volume _).ae_le (ae_domain h ha.le hi)
  rw [(mean_eq ha _).2]
  refine Eq.trans (b := ∫ z, V (r,z.2) z.1 ∂P.prod (spatialMeasure a)) ?_ ?_
  · erw [integral_prod _ hj]
    apply integral_congr_ae
    filter_upwards [hx.agrees] with ω hw
    rw [spatialMean_apply]
    exact integral_congr_ae hw
  erw [integral_prod_symm _ hj]
  rw [← integral_zero ℝ ℝ (μ := spatialMeasure a)]
  apply integral_congr_ae
  filter_upwards [hd] with x hx'
  have hf := (heatDomain_iff_memLp h).mp hx'
  have he := integralUpTo_setIntegral_sub W (h.heatIntegrand s r x) hf
    (show (0:ℝ≥0) ≤ r from bot_le) MeasurableSet.univ
  rw [integralUpTo_zero,sub_zero,setIntegral_univ] at he
  have hh := at_site W h (s := s) ⟨(r,x),hx'⟩
  refine (integral_congr_ae (hV.agrees r x hx')).trans ?_
  exact (congrArg (fun Z : Lp ℝ 2 P => ∫ ω, Z ω ∂P) hh.symm).trans he

end SheTheorem.Linear
