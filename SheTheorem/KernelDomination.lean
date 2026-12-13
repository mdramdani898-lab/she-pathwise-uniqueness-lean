module

public import SheTheorem.HeatDerivatives
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section
open MeasureTheory Real Set
noncomputable section
namespace SheTheorem
variable {t s : ℝ}

theorem heatKernel_integrable (ht : 0 < t) : Integrable (heatKernel t) := by
  simpa only [zero_sub, heatKernel_neg] using integrable_heatKernel_sub ht 0

theorem heatKernel_mass (ht : 0 < t) : (∫ z, heatKernel t z) = 1 := by
  simpa only [zero_sub, heatKernel_neg] using integral_heatKernel_sub ht 0

theorem continuous_kernelD (ht : 0 < t) : Continuous (kernelD t) :=
  ((continuous_id'.div_const t).neg).mul (continuous_heatKernel ht)

theorem continuous_kernelDD (ht : 0 < t) : Continuous (kernelDD t) :=
  (((continuous_id'.pow 2).div_const (t^2)).sub continuous_const).mul (continuous_heatKernel ht)

theorem integrable_kernelD (ht : 0 < t) : Integrable (kernelD t) := by
  have hi := (integrable_mul_exp_neg_mul_sq (show 0 < 1/(2*t) by positivity)).const_mul
    (-(√(2*π*t))⁻¹ / t)
  refine hi.congr (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [kernelD,heatKernel,ite_eq_left ht,show -(1/(2*t))*z^2 = -(z^2)/(2*t) by ring]
  ring

/-- One integrable envelope for the entire positive-time neighborhood (t/2,2t). -/
def kernelEnvelope (t z : ℝ) : ℝ :=
  (z^2 / (t/2)^2 + 1 / (t/2)) * ((√(2*π*(t/2)))⁻¹ * exp (-(1/(4*t))*z^2))

theorem integrable_kernelEnvelope (ht : 0 < t) : Integrable (kernelEnvelope t) := by
  have hb : 0 < 1/(4*t) := by positivity
  have hi : Integrable (fun z : ℝ => z^2 * exp (-(1/(4*t))*z^2)) := by
    simpa only [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hb
      (by norm_num : (-1 : ℝ) < 2)
  refine ((hi.const_mul ((√(2*π*(t/2)))⁻¹ / (t/2)^2)).add
    ((integrable_exp_neg_mul_sq hb).const_mul ((√(2*π*(t/2)))⁻¹ / (t/2)))).congr
      (Filter.Eventually.of_forall fun z => ?_)
  simp only [kernelEnvelope,Pi.add_apply]
  ring

theorem kernelDD_dom (ht : 0 < t) (hs : s ∈ Ioo (t/2) (2*t)) (z : ℝ) :
    ‖kernelDD s z‖ ≤ kernelEnvelope t z := by
  have hs0 := (half_pos ht).trans hs.1
  have hroot := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs.1.le
    (show 0 ≤ 2*π by positivity))
  have he : -(z^2)/(2*s) ≤ -(1/(4*t))*z^2 := by
    rw [neg_div,neg_mul,show 1/(4*t)*z^2 = z^2/(4*t) by ring]
    exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by linarith [hs.2]))
  have hp : heatKernel s z ≤ (√(2*π*(t/2)))⁻¹ * exp (-(1/(4*t))*z^2) := by
    rw [heatKernel,ite_eq_left hs0]
    exact mul_le_mul (by simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hroot)
      (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)
  rw [kernelDD,norm_mul,Real.norm_eq_abs (heatKernel s z),abs_of_pos (heatKernel_pos hs0 z)]
  refine mul_le_mul ((norm_sub_le _ _).trans ?_) hp (heatKernel_nonneg _ _) (by positivity)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ z^2 / s^2),
    abs_of_nonneg (by positivity : 0 ≤ 1/s)]
  exact add_le_add (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (pow_le_pow_left₀ (half_pos ht).le hs.1.le 2))
    (one_div_le_one_div_of_le (half_pos ht) hs.1.le)

theorem integrable_kernelDD (ht : 0 < t) : Integrable (kernelDD t) :=
  (integrable_kernelEnvelope ht).mono' (continuous_kernelDD ht).aestronglyMeasurable
    (Filter.Eventually.of_forall (kernelDD_dom ht ⟨by linarith,by linarith⟩))

end SheTheorem
