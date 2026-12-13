module
public import SheTheorem.Linear.BlockAbsorb
public import SheTheorem.Linear.StoppedResidual

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear
open WeightedConvolution
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {A D : SolutionField Ω} {a γ : ℝ} {T : ℝ≥0}

variable {s t r : ℝ≥0}

theorem l1_to_l2 (ha : 0 < a) (X : State P a) :
    expectedL1 X ≤ √((spatialMeasure a).real univ) * ‖X‖ := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial ha
  let f := Lp.const 2 (spatialMeasure a) (1:ℝ)
  let Z := Lp.const 2 P f
  have he : mean P ha |X| = ⟪Z, |X|⟫_ℝ := by
    rw [(mean_eq ha _).2,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 P f] with ω hw
    change Z ω = f at hw
    rw [hw]
    rfl
  rw [← mean_abs ha,he]
  refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
  have hf : ‖f‖ = √((spatialMeasure a).real univ) := by
    unfold f
    exact (Lp.norm_const' (p := 2) (μ := spatialMeasure a) (c := (1:ℝ)) (by norm_num) (by norm_num)).trans (by norm_num [Real.sqrt_eq_rpow])
  have hz : ‖Z‖ = ‖f‖ := by
    unfold Z
    exact (Lp.norm_const' (p := 2) (μ := P) (c := f) (by norm_num) (by norm_num)).trans (by simp)
  rw [hz,hf,norm_abs_eq_norm]

theorem error_moment (β : Multiplier F s t) (X : Trial P F s t a)
    (R : SolutionField Ω) (ha : 0 < a) {q : ℝ} (hq : q.toNNReal ∈ Ioc s t) :
    moment P (β.mul X + R) a q ≤
      2 * (ENNReal.ofReal ((β.K:ℝ)^2 * X.size 0) + moment P R a q) := by
  have he : β.mul X + R = subField (β.mul X) (-R) := by
    funext t ω x; simp [subField]
  rw [he]
  refine (moment_sub (β.predictable X) (-R) a q).trans ?_
  have hi : moment P (-R) a q = moment P R a q := by simp [moment]
  rw [hi]
  have hs : ‖X.state q.toNNReal‖^2 ≤ X.size 0 := by
    simpa [discount] using X.le_size (υ := 0) le_rfl (Ioc_subset_Icc_self hq)
  exact mul_le_mul_right (add_le_add_left ((β.moment_le X ha hq).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hs (sq_nonneg _)))) _) _

/-- Lemma 2.10 in the actual weighted Hilbert classes. The only stochastic
input is the convolution estimate (8) at each time, with its actual integrand. -/
theorem block_error (X : Trial P F s t a) (β : Multiplier F s t)
    (R : SolutionField Ω) (ha : 0 < a) (hst : s ≤ t)
    (h : PositiveExponent) (hw : (t:ℝ)-s ≤ h.val) (htilt : exp (a^2*h.val/4) ≤ √π)
    (hβ : β.K = radius h)
    (hx : ∀ r ∈ Icc s t, ENNReal.ofReal (‖X.state r‖^2) ≤ cost P (β.mul X + R) s r a a)
    (hp : PredictableField F R) {M : ℝ} (hM : 0 ≤ M)
    (he : ∀ q ∈ Ioo (s:ℝ) t, moment P R a q = ENNReal.ofReal (Residual.energy P a R q))
    (hb : ∀ q ∈ Ioo (s:ℝ) t, Residual.energy P a R q ≤ M) :
    expectedL1 (X.state t) ≤ 2 * √((spatialMeasure a).real univ) *
      (M * ∫ q in Ioo (s:ℝ) t, Residual.energy P a R q)^(1/4:ℝ) := by
  let f := Residual.energy P a R
  have hn : ∀ q, 0 ≤ f q := Residual.energy_nn _ _ _
  have hm := Residual.energy_meas P a hp
  have hi : IntegrableOn f (Ioo (s:ℝ) t) := by
    refine (integrable_const M).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
    rw [Real.norm_of_nonneg (hn q)]; exact hb q hq
  let V := M * ∫ q in Ioo (s:ℝ) t, f q
  have hV : 0 ≤ V := mul_nonneg hM (integral_nonneg hn)
  have hB := X.size_nonneg (υ := 0) le_rfl hst
  have hrec : X.size 0 ≤ X.size 0/2 + 2*√V := by
    refine csSup_le (Set.Nonempty.image _ (nonempty_Icc.mpr hst)) ?_
    rintro _ ⟨r,hr,rfl⟩
    simp only [discount,zero_mul,neg_zero,exp_zero,one_mul]
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ((hx r hr).trans ?_)
    refine le_trans (lintegral_mono_ae ?_) (Abel.absorb (show (s:ℝ) ≤ r from hr.1)
      (show (r:ℝ) ≤ t from hr.2) hw htilt hB hM hm hn hb hi)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
    have hq' : q ∈ Ioo (s:ℝ) t := ⟨hq.1,hq.2.trans_le hr.2⟩
    have hu := error_moment (P := P) β X R ha (of_lag hr.2 hq)
    rw [hβ,he q hq'] at hu
    exact mul_le_mul_right hu _
  have hq : ‖X.state t‖^2 ≤ X.size 0 := by
    simpa [discount] using X.le_size (υ := 0) le_rfl (r := t) ⟨hst,le_rfl⟩
  have hu : ‖X.state t‖ ≤ 2 * √(√V) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (Real.sqrt_nonneg _)]
    linarith
  have hv : √(√V) = V^(1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hV]
    norm_num
  rw [hv] at hu
  exact (l1_to_l2 ha _).trans ((mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _)).trans_eq
    (by unfold V f;ring))

end SheTheorem.Linear
