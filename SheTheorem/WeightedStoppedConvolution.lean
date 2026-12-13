module

public import SheTheorem.WeightedIsometry

@[expose] public section
open MeasureTheory Set Filter Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.WeightedConvolution

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {B : SolutionField Ω} {s r : ℝ≥0} {a : ℝ}

/-- Integrate the time singularity exactly, including the empty interval. -/
theorem lag_mass (hsr : s ≤ r) :
    (∫⁻ q in Ioo (s:ℝ) (r:ℝ), ENNReal.ofReal (lag 0 (r-q))) =
      ENNReal.ofReal (√((r:ℝ)-s) / √π) := by
  obtain ⟨hi,he⟩ := invSqrt_lag_interval (show (s:ℝ) ≤ r from hsr) le_rfl
  have eq : (fun q : ℝ => lag 0 (r-q)) =
      (fun q : ℝ => (2 * √π)⁻¹ * (√((r:ℝ)-q))⁻¹) := by
    funext q
    simp only [lag,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_div,exp_zero,
      Real.sqrt_mul pi_pos.le,one_div,mul_inv]
    ring
  have hi' : IntegrableOn (fun q : ℝ => lag 0 (r-q)) (Ioo (s:ℝ) (r:ℝ)) := by
    rw [eq]
    exact hi.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (Eventually.of_forall fun q => lag_nonneg _ _)]
  congr 1
  rw [eq,integral_const_mul,he,sub_self,Real.sqrt_zero,sub_zero]
  ring

omit [IsProbabilityMeasure P] in
theorem cost_of_moment_bound (hsr : s ≤ r) {M : ℝ≥0∞}
    (hb : ∀ᵐ q ∂volume.restrict (Ioo (s:ℝ) (r:ℝ)), moment P B a q ≤ M) :
    cost P B s r a 0 ≤ ENNReal.ofReal (√((r:ℝ)-s) / √π) * M := by
  rw [← lag_mass hsr,← lintegral_mul_const _ (by unfold lag; fun_prop)]
  exact lintegral_mono_ae (hb.mono fun _ hq => mul_le_mul_right hq _)

/-- A uniform exponential second-moment estimate strictly below the weight
exponent gives (7). This is only a sufficient condition. -/
theorem finiteInput_of_exponential (h : PredictableField F B) (ha : 0 ≤ a) (hsr : s ≤ r)
    {M b : ℝ} (hM : 0 ≤ M) (hb : b < a)
    (hu : ∀ q ∈ Ioo s r, ∀ y, Integrable (fun ω => B q ω y ^ 2) P ∧
      (∫ ω, B q ω y ^ 2 ∂P) ≤ M * exp (b * |y|)) : FiniteInput P B s r a := by
  let G := fun y : ℝ => M * exp (-(a-b)*|y|)
  have hG : Integrable G := (integrable_exp_neg_abs (sub_pos.mpr hb)).const_mul _
  have hfin : (∫⁻ y, ENNReal.ofReal (G y)) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hG.aestronglyMeasurable
      (Eventually.of_forall fun _ => mul_nonneg hM (exp_pos _).le)).mpr hG
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
  apply cost_of_moment_bound hsr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
  have hq' : q.toNNReal ∈ Ioo s r := by
    have hq0 := s.property.trans hq.1.le
    simp only [mem_Ioo,← NNReal.coe_lt_coe,Real.coe_toNNReal _ hq0]
    exact hq
  have hm : Measurable (fun z : Ω × ℝ => ENNReal.ofReal (stabilityWeight a z.2) *
      ENNReal.ofReal (B q.toNNReal z.1 z.2 ^ 2)) :=
    (((continuous_stabilityWeight a).measurable.comp measurable_snd).ennreal_ofReal).mul
      ((((measurable_B h).comp ((measurable_const.prodMk measurable_snd).prodMk
        measurable_fst)).pow_const 2).ennreal_ofReal)
  unfold moment
  rw [lintegral_lintegral_swap (f := fun ω y => ENNReal.ofReal (stabilityWeight a y) *
    ENNReal.ofReal (B q.toNNReal ω y ^ 2)) hm.aemeasurable]
  apply lintegral_mono
  intro y
  obtain ⟨hi,hy⟩ := hu _ hq' y
  dsimp only
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (stabilityWeight_pos _ _).le]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left hy (stabilityWeight_pos _ _).le).trans ?_
  refine (mul_le_mul_of_nonneg_right (stabilityWeight_le ha y)
    (mul_nonneg hM (exp_pos _).le)).trans ?_
  rw [mul_left_comm,← exp_add,show -a * |y| + b * |y| = -(a-b)*|y| by ring]

theorem finiteInput_stoppedDiffusion {τ : Ω → WithTop ℝ≥0} {u : SolutionField Ω}
    {b σ : Coefficient} (hu : PredictableField F u) (hτ : IsStoppingTime F τ)
    (hσ : Measurable σ) (hH : ConditionH b σ) (hsr : s ≤ r)
    (κ : PositiveExponent) (ha : 2 * κ.val < a) {n : ℝ} (hn : 0 ≤ n)
    (hloc : ∀ᵐ ω ∂P, ∀ q ≤ r, (q : WithTop ℝ≥0) ≤ τ ω →
      ∀ y, temWeight κ y * |u q ω y| ≤ n) :
    FiniteInput P (stoppedDiffusion τ σ u) s r a := by
  obtain ⟨M,hM,hb⟩ := secondMoment_stoppedDiffusion P hu hτ hσ hH s κ hn hloc
  exact finiteInput_of_exponential (hu.stoppedDiffusion hτ hσ)
    (by linarith [κ.property]) hsr hM ha hb

end SheTheorem.WeightedConvolution
