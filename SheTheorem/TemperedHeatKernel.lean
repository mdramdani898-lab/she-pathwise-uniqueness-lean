module

public import SheTheorem.HeatKernel
public import SheTheorem.CTem

@[expose] public section
open MeasureTheory
noncomputable section
namespace SheTheorem

/-- Completing the square handles both signs of the exponential tilt. -/
theorem heatKernel_exp_tilt {t : ℝ} (ht : 0 < t) (a x : ℝ) :
    Integrable (fun y => heatKernel t (x - y) * Real.exp (a * y)) volume ∧
    (∫ y, heatKernel t (x - y) * Real.exp (a * y)) = Real.exp (a * x + a ^ 2 * t / 2) := by
  have he (y : ℝ) : heatKernel t (x - y) * Real.exp (a * y) =
      Real.exp (a * x + a ^ 2 * t / 2) * heatKernel t (x + a * t - y) := by
    have h : -(x - y)^2 / (2*t) + a*y =
        (a*x + a^2*t/2) + -(x + a*t - y)^2 / (2*t) := by
      field_simp
      ring
    simp only [heatKernel,ite_eq_left ht]
    rw [mul_assoc,← Real.exp_add,h,Real.exp_add]
    ring
  simp_rw [he]
  exact ⟨(integrable_heatKernel_sub ht _).const_mul _, by
    rw [integral_const_mul,integral_heatKernel_sub ht,mul_one]⟩

/-- The positive-lag convolution is defined for every tempered continuous input,
with a bound in the same exponential weight as the input. -/
theorem CTem.heatKernel_bound (f : CTem) {t : ℝ} (ht : 0 < t) (μ : PositiveExponent)
    {M : ℝ} (hM : ∀ y, temWeight μ y * |f y| ≤ M) (x : ℝ) :
    Integrable (fun y => heatKernel t (x - y) * f y) volume ∧
      temWeight μ x * |∫ y, heatKernel t (x - y) * f y| ≤
        2 * M * Real.exp (μ.val ^ 2 * t / 2) := by
  let a := μ.val
  have ha : 0 < a := μ.property
  have hM0 : 0 ≤ M := (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)).trans (hM 0)
  let g (b y : ℝ) := heatKernel t (x - y) * Real.exp (b*y)
  have h₁ := heatKernel_exp_tilt ht a x
  have h₂ := heatKernel_exp_tilt ht (-a) x
  have hi : Integrable (fun y => M * (g a y + g (-a) y)) volume :=
    (h₁.1.add h₂.1).const_mul M
  have hb (y : ℝ) : ‖heatKernel t (x - y) * f y‖ ≤ M * (g a y + g (-a) y) := by
    have hfy : |f y| ≤ M * Real.exp (a * |y|) := by
      have h := mul_le_mul_of_nonneg_right (hM y) (Real.exp_pos (a * |y|)).le
      change Real.exp (-a * |y|) * |f y| * _ ≤ _ at h
      rwa [mul_right_comm,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,one_mul] at h
    have hsum : Real.exp (a * |y|) ≤ Real.exp (a*y) + Real.exp (-a*y) := by
      rcases le_total 0 y with h|h
      · rw [abs_of_nonneg h]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_nonpos h,mul_neg,← neg_mul]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (heatKernel_pos ht _)]
    refine (mul_le_mul_of_nonneg_left (hfy.trans (mul_le_mul_of_nonneg_left hsum hM0))
      (heatKernel_nonneg _ _)).trans_eq ?_
    unfold g
    ring
  refine ⟨hi.mono' (((continuous_heatKernel ht).comp
    (continuous_const.sub continuous_id')).mul f.toContinuousMap.continuous).aestronglyMeasurable
    (ae_of_all _ hb),?_⟩
  have h := norm_integral_le_of_norm_le hi (f := fun y => heatKernel t (x - y) * f y)
    (ae_of_all _ hb)
  rw [Real.norm_eq_abs,integral_const_mul,integral_add h₁.1 h₂.1,h₁.2,h₂.2] at h
  apply le_trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
  change Real.exp (-a * |x|) * _ ≤ 2 * M * Real.exp (a^2*t/2)
  rw [mul_left_comm (Real.exp (-a * |x|)) M]
  have hpos : Real.exp (-a * |x|) * Real.exp (a * x + a^2*t/2) ≤ Real.exp (a^2*t/2) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left (le_abs_self x) ha.le]
  have hneg : Real.exp (-a * |x|) * Real.exp (-a * x + (-a)^2*t/2) ≤ Real.exp (a^2*t/2) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs x) ha.le]
  rw [mul_add (Real.exp (-a * |x|))]
  exact (mul_le_mul_of_nonneg_left (add_le_add hpos hneg) hM0).trans_eq (by ring)

theorem CTem.integrable_heatKernel (f : CTem) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y => heatKernel t (x - y) * f y) volume := by
  let μ : PositiveExponent := ⟨1,zero_lt_one⟩
  exact (f.heatKernel_bound ht μ (f.bounded μ).choose_spec x).1

end SheTheorem
