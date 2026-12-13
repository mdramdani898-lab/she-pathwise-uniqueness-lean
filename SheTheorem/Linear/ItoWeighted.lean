module
public import SheTheorem.Linear.ItoIBP
public import SheTheorem.Linear.ItoDerivatives
public import SheTheorem.Linear.ItoExpectation

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear.Ito
open Moments Point

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {N C V : ℝ≥0 → Ω → ℝ} {s t r : ℝ≥0} {a δ x : ℝ}
    {ε : ℝ≥0} {D : Data P F s t a} {Y : Trial P F s t a}
    {hd : 0 < δ} {K : ℝ} {q : ℕ → ℝ≥0}

open WeightedConvolution

theorem heat_nonnegative {f : ℝ → ℝ} (hd : 0 < δ)
    (hf : ∀ᵐ y ∂spatialMeasure a, 0 ≤ f y) (x : ℝ) : 0 ≤ heatAverage f δ x := by
  rw [heatAverage_eq_sub _ hd]
  have he : ∀ᵐ y ∂volume, 0 ≤ f y := (volume_ac a).ae_le hf
  exact integral_nonneg_of_ae (he.mono fun _ hy => mul_nonneg (heatKernel_nonneg _ _) hy)

theorem initial_zero (hp : D.Nonnegative) (hd : 0 < δ) (x : ℝ) :
    (∫ ω, ψ (heatAverage (D.initial ω) δ x) ∂P) = 0 := by
  rw [← integral_zero Ω ℝ (μ := P)]
  apply integral_congr_ae
  filter_upwards [(Lp.coeFn_nonneg _).mpr hp.1] with ω hw
  have he := heat_nonnegative hd ((Lp.coeFn_nonneg _).mpr hw) x
  simp [ψ,neg,max_eq_right (neg_nonpos.mpr he)]

theorem weighted (ha : 0 < a) (hd : 0 < δ) {f b : ℝ → ℝ}
    (mf : Measurable f) (hf : MemLp f 2 (spatialMeasure a))
    (mb : Measurable b) (hb : MemLp b 2 (spatialMeasure a))
    (hn : ∀ᵐ y ∂spatialMeasure a, 0 ≤ b y) :
    let g := heatAverage f δ
    let L := fun x => ψ₁ (g x) * ((1/2:ℝ) * deriv (deriv g) x + heatAverage b δ x)
    Integrable L (spatialMeasure a) ∧ Integrable (fun x => ψ (g x)) (spatialMeasure a) ∧
      (∫ x, L x ∂spatialMeasure a) ≤ a^2 / 2 * ∫ x, ψ (g x) ∂spatialMeasure a := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial ha
  let g := heatAverage f δ
  have hg := (heatAverage_L2 ha.le hd.le mf hf).1
  have hd₁ (x) : HasDerivAt g (deriv g x) x :=
    (first_derivative ha hd hf x).differentiableAt.hasDerivAt
  have hd₂ (x) : HasDerivAt (deriv g) (deriv (deriv g) x) x :=
    (second_derivative ha hd hf x).differentiableAt.hasDerivAt
  obtain ⟨hi,hj⟩ := heat_derivatives_mem ha hd mf hf
  have hm := cont₁.comp_aestronglyMeasurable hg.aestronglyMeasurable
  have hq : ∀ᵐ x ∂spatialMeasure a, ‖ψ₁ (g x)‖ ≤ 1 := Eventually.of_forall fun _ => abs₁ _
  have hB := (heatAverage_L2 ha.le hd.le mb hb).1
  have hu := (((hj.const_mul (1/2:ℝ)).add hB).integrable (by norm_num)).bdd_mul hm hq
  refine ⟨hu,ψ_int (hg.integrable (by norm_num)),?_⟩
  have hw := ibp ha hd₁ hd₂ hg hi hj
  have hz := (hj.integrable (by norm_num)).bdd_mul hm hq
  refine (integral_mono hu (hz.const_mul (1/2:ℝ)) ?_).trans ?_
  · intro x
    have he := mul_nonpos_of_nonpos_of_nonneg (bounds (g x)).1.2 (heat_nonnegative hd hn x)
    change ψ₁ (g x) * (1/2 * deriv (deriv g) x + heatAverage b δ x) ≤
      1/2 * (ψ₁ (g x) * deriv (deriv g) x)
    linarith
  rw [integral_const_mul]
  change 1/2 * (∫ x, ψ₁ (g x) * deriv (deriv g) x ∂spatialMeasure a) ≤
    a^2 / 2 * ∫ x, ψ (g x) ∂spatialMeasure a
  linarith

theorem weighted_drift (hp : D.Nonnegative) (Y : Trial P F s t a) (hd : 0 < δ) :
    ∀ᵐ q ∂clock s t, ∀ᵐ ω ∂P,
      let g := heatAverage (Y.field q.toNNReal ω) δ
      let L := fun x => ψ₁ (g x) * physical D Y δ x (q,ω)
      Integrable L (spatialMeasure a) ∧ Integrable (fun x => ψ (g x)) (spatialMeasure a) ∧
        (∫ x, L x ∂spatialMeasure a) ≤ a^2 / 2 * ∫ x, ψ (g x) ∂spatialMeasure a := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,D.repr,hp.2] with q hq he hn
  filter_upwards [Y.repr _ (clock_mem hq),he,(Lp.coeFn_nonneg _).mpr hn] with ω hy hb hz
  have hm {H : SolutionField Ω} (hh : PredictableField F H) : Measurable (H q.toNNReal ω) :=
    (measurable_field hh).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id'))
  refine weighted D.positive hd (hm Y.pred) ((Lp.memLp _).ae_eq hy) (hm D.pred)
    ((Lp.memLp _).ae_eq hb) ?_
  filter_upwards [(Lp.coeFn_nonneg _).mpr hz,hb] with z ha he
  exact ha.trans_eq he

/-- Bound on the limiting correction at fixed ε > 0. This does not yet
exchange the limit in the state-smoothing parameter with the integral. -/
theorem correction_bound (D : Data P F s t a) (Y : Trial P F s t a)
    (he : 0 < ε) (hr : r ∈ Ioc s t) (ω : Ω) (x : ℝ) :
    (1/2:ℝ) * ψ₂ (Y.field r ω x) *
      (∫ y, (D.β.field r ω x * Y.field r ω x * heatKernel ε (x-y))^2) ≤
      (3 * (D.β.K : ℝ)^2 * heatKernel (2 * ε) 0) * ψ (Y.field r ω x) := by
  rw [raw_energy D Y ε he]
  let b := D.β.field r ω x
  let z := Y.field r ω x
  let p := heatKernel (2 * ε) 0
  have hp : 0 ≤ p := heatKernel_nonneg _ _
  have hb : b^2 ≤ (D.β.K : ℝ)^2 := by
    rw [← sq_abs b]
    exact pow_le_pow_left₀ (abs_nonneg b) (D.β.bound r hr ω x) 2
  calc
    _ = (1/2:ℝ) * p * (b^2 * (z^2 * ψ₂ z)) := by dsimp [p,b,z]; ring
    _ ≤ (1/2:ℝ) * p * ((D.β.K : ℝ)^2 * (6 * ψ z)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hb (eq34 z).2 (eq34 z).1 (sq_nonneg _))
        (by positivity)
    _ = _ := by dsimp [p,z]; ring

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

/-- Nonnegative input data remove the initial contribution; the signed
multiplier and the noise still occur in the full energy term. -/
theorem positive_data_identity (hp : D.Nonnegative) (W : WhiteNoise P F)
    (ε : ℝ≥0) (hd : 0 < δ) (x : ℝ) (hr : r ∈ Ioc s t) :
    let Z := Smooth.solution W ε D
    (∫ ω, ψ (heatAverage (Z.field r ω) δ x) ∂P) =
      (∫ ω, driftTerm D Z δ x r ω ∂P) + (1/2:ℝ) * ∫ ω, noiseTerm D Z ε hd x r ω ∂P := by
  have he := (solution_expectation D W ε hd x (Ioc_subset_Icc_self hr)).2.2.2.2
  rw [initial_zero hp hd x,sub_zero] at he
  simpa only [smoothed,ite_eq_right hr.1.ne'] using he

end SheTheorem.Linear.Ito
