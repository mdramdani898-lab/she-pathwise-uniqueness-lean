module
public import SheTheorem.Linear.MassHeat

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear
open WeightedConvolution HilbertIntegral

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a : ℝ} {δ ε : ℝ≥0}
    {D : Data P F s t a} {Y : Trial P F s t a} {W : WhiteNoise P F}


theorem forcing_l1_integrable (D : Data P F s t a) (hr : r ≤ t) :
    IntegrableOn (fun q : ℝ => exp (a^2/2 * (r-q)) * expectedL1 (D.rows q.toNNReal))
      (Ioc (s:ℝ) (r:ℝ)) := by
  have hi := (mean P D.positive).integrable_comp
    ((D.absolute.energy.mono_measure (Point.clock_le s hr)).integrable (by norm_num))
  have hm : Measurable (fun q : ℝ => exp (a^2/2 * (r-q))) := by fun_prop
  have hb : ∀ᵐ q ∂Point.clock s r, ‖exp (a^2/2 * (r-q))‖ ≤ exp (a^2/2 * r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (s.property.trans hq.1.le)) (by positivity)
  refine (hi.bdd_mul hm.aestronglyMeasurable hb).congr ?_
  filter_upwards [] with q
  exact congrArg (exp (a^2/2 * (r-q)) * ·) (mean_abs D.positive (D.rows q.toNNReal))

theorem mean_drift (D : Data P F s t a) (hr : r ≤ t)
    (hi : IntegrableOn (driftAt D.positive.le D.absolute.rows r) (Ioc (s:ℝ) (r:ℝ))) :
    mean P D.positive (drift D.positive.le D.absolute.rows s r) ≤
      ∫ q in Ioc (s:ℝ) (r:ℝ), exp (a^2/2 * (r-q)) * expectedL1 (D.rows q.toNNReal) := by
  rw [drift,← (mean P D.positive).integral_comp_comm hi]
  refine integral_mono_ae ((mean P D.positive).integrable_comp hi) (forcing_l1_integrable D hr) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
  have hx := mean_heat D.positive (r-q.toNNReal) (D.rows q.toNNReal)
  rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr hq.2),
    Real.coe_toNNReal _ (s.property.trans hq.1.le),← div_mul_eq_mul_div] at hx
  exact hx

variable [F.IsComplete P] [F.IsRightContinuous]

/-- Proposition 2.8(ii), equation (9), with c = a²/2 and the two
distinct time lags. The signed multiplier does not enter this bound. -/
theorem solution_l1 (W : WhiteNoise P F) (D : Data P F s t a) (hr : r ∈ Icc s t) :
    expectedL1 ((solution W D).state r) ≤
      exp (a^2/2 * ((r:ℝ)-s)) * expectedL1 D.initial +
        ∫ q in Ioc (s:ℝ) (r:ℝ), exp (a^2/2 * (r-q)) * expectedL1 (D.rows q.toNNReal) := by
  rw [← mean_abs D.positive ((solution W D).state r)]
  refine (mean_mono D.positive (solution_domination W D hr)).trans ?_
  obtain ⟨hi,hz⟩ := solution_solves W D.absolute r hr
  rw [hz,step,map_add,map_add,mean_noise,add_zero]
  refine add_le_add ?_ (mean_drift D hr.2 hi)
  have he := mean_heat D.positive (r-s) D.initial
  rw [NNReal.coe_sub hr.1,← div_mul_eq_mul_div] at he
  exact he

/-- The conclusion is independent of the choice of predictable representative. -/
theorem Solves.l1 (hy : Solves W D Y) (hr : r ∈ Icc s t) :
    expectedL1 (Y.state r) ≤
      exp (a^2/2 * ((r:ℝ)-s)) * expectedL1 D.initial +
        ∫ q in Ioc (s:ℝ) (r:ℝ), exp (a^2/2 * (r-q)) * expectedL1 (D.rows q.toNNReal) := by
  rw [solution_unique W D hy r hr]
  exact solution_l1 W D hr


omit [IsProbabilityMeasure P] in
theorem expectedL1_sub {X Z : State P a} {f g : Ω → ℝ → ℝ}
    (hf : Represents X f) (hg : Represents Z g) :
    expectedL1 (X-Z) = ∫ ω, weightedL1 a (f ω) (g ω) ∂P := by
  apply integral_congr_ae
  filter_upwards [hf,hg,Lp.coeFn_sub X Z] with ω h₁ h₂ he
  rw [he,Pi.sub_apply,weightedL1,← spatial_integral a (fun x => |f ω x - g ω x|)]
  apply integral_congr_ae
  filter_upwards [h₁,h₂,Lp.coeFn_sub (X ω) (Z ω)] with x hx hy hz
  rw [hz,Pi.sub_apply,hx,hy]

/-- Proposition 2.8: uniqueness at every fixed time in the specified
Hilbert classes, positivity and the signed bound with integrable RHS. -/
theorem proposition_2_8 (W : WhiteNoise P F) (D : Data P F s t a) :
    ∃ Z : Trial P F s t a, Solves W D Z ∧
      (∀ Y, Solves W D Y → ∀ r ∈ Icc s t, Y.state r = Z.state r) ∧
      ∀ r ∈ Icc s t, (D.Nonnegative → 0 ≤ Z.state r) ∧
        IntegrableOn (fun q : ℝ => exp (a^2/2 * (r-q)) * expectedL1 (D.rows q.toNNReal))
          (Ioc (s:ℝ) (r:ℝ)) ∧
        expectedL1 (Z.state r) ≤ exp (a^2/2 * ((r:ℝ)-s)) * expectedL1 D.initial +
          ∫ q in Ioc (s:ℝ) (r:ℝ), exp (a^2/2 * (r-q)) * expectedL1 (D.rows q.toNNReal) :=
  ⟨solution W D,solution_solves W D,fun _ hy => solution_unique W D hy,
    fun _ hr => ⟨fun hp => solution_nonnegative hp W hr,forcing_l1_integrable D hr.2,
      solution_l1 W D hr⟩⟩

namespace Stopped
variable {τ : Ω → WithTop ℝ≥0} {T : ℝ≥0} {b σ : Coefficient} {κ : PositiveExponent} {n : ℝ}
    (L R : Stopped W b σ τ T κ n) (ha : 0 < a) (hk : 2*κ.val < a)
    (hs : s ≤ T) (ht : t ≤ T) (h : PositiveExponent)

theorem auxiliary_l1 (hr : r ∈ Icc s t) :
    expectedL1 ((L.auxiliary R ha hk hs ht h).state r) ≤
      exp (a^2/2 * ((r:ℝ)-s)) * expectedL1 (L.X ha hk s - R.X ha hk s) +
        ∫ q in Ioc (s:ℝ) (r:ℝ), exp (a^2/2 * (r-q)) *
          expectedL1 (L.g ha hk q.toNNReal - R.g ha hk q.toNNReal) :=
  solution_l1 W (L.comparison R ha hk hs ht h) hr


/-- Equation (9) for the actual comparison input, expressed using the two
continued fields and the two stopped drifts. -/
theorem auxiliary_weightedL1 (hr : r ∈ Icc s t) :
    expectedL1 ((L.auxiliary R ha hk hs ht h).state r) ≤
      exp (a^2/2 * ((r:ℝ)-s)) * (∫ ω, weightedL1 a (L.U s ω) (R.U s ω) ∂P) +
        ∫ q in Ioc (s:ℝ) (r:ℝ), exp (a^2/2 * (r-q)) *
          (∫ ω, weightedL1 a (L.G q.toNNReal ω) (R.G q.toNNReal ω) ∂P) := by
  refine (L.auxiliary_l1 R ha hk hs ht h hr).trans_eq ?_
  rw [expectedL1_sub (L.reprX ha hk hs) (R.reprX ha hk hs)]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
  have hT := (Point.clock_mem hq).2.trans (hr.2.trans ht)
  rw [expectedL1_sub (L.reprG ha hk hT) (R.reprG ha hk hT)]

end Stopped
end SheTheorem.Linear
