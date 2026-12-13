module
public import SheTheorem.Linear.Noise
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section
open MeasureTheory Set Filter Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear
open WeightedConvolution

def singular (d u : ℝ) := exp (-(d*u)) / (2 * √(π*u))

theorem singular_mass {d : ℝ} (hd : 0 < d) :
    IntegrableOn (singular d) (Ioi 0) ∧
      (∫ u in Ioi (0:ℝ), singular d u) = 1/(2*√d) := by
  have he : (∫ u in Ioi (0:ℝ), (√u)⁻¹ * exp (-(d*u))) = √(π/d) := by
    refine Eq.trans (integral_congr_ae ?_) ((Real.integral_rpow_mul_exp_neg_mul_Ioi
      (by norm_num : (0:ℝ) < 1/2) hd).trans ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [show (1/2:ℝ)-1 = -(1/2:ℝ) by norm_num,Real.rpow_neg (le_of_lt hu),Real.sqrt_eq_rpow]
    rw [Real.Gamma_one_half_eq,← Real.sqrt_eq_rpow,← Real.sqrt_mul (by positivity),
      show (1/d)*π = π/d by ring]
  have hi : (∫ u in Ioi (0:ℝ), singular d u) = 1/(2*√d) := by
    have eq (u : ℝ) : singular d u = (2 * √π)⁻¹ * ((√u)⁻¹ * exp (-(d*u))) := by
      rw [singular,Real.sqrt_mul pi_pos.le,div_eq_mul_inv,mul_inv,mul_inv]
      ring
    simp_rw [eq,integral_const_mul,he,Real.sqrt_div pi_pos.le]
    field_simp
  refine ⟨?_,hi⟩
  by_contra h
  exact (show (0:ℝ) < 1/(2*√d) by positivity).ne (by rw [← hi,integral_undef h])

theorem singular_interval {d l r : ℝ} (hd : 0 < d) (hl : l ≤ r) :
    (∫⁻ q in Ioo l r, ENNReal.ofReal (singular d (r-q))) ≤ ENNReal.ofReal (1/(2*√d)) := by
  obtain ⟨hi,he⟩ := singular_mass hd
  have hsub : Ioo 0 (r-l) ⊆ Ioi 0 := fun _ h => h.1
  have hn : ∀ u, 0 ≤ singular d u := by intro u; unfold singular; positivity
  have hI := (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_nonneg.mpr hl)).mpr
    (hi.mono_set hsub)
  have hJ : IntegrableOn (fun q => singular d (r-q)) (Ioo l r) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hl).mp
    simpa only [sub_zero,sub_sub_cancel] using (hI.comp_sub_left r).symm
  rw [← ofReal_integral_eq_lintegral_ofReal hJ (Eventually.of_forall fun _ => hn _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hl,
    intervalIntegral.integral_comp_sub_left (singular d),sub_self,
    intervalIntegral.integral_of_le (sub_nonneg.mpr hl),integral_Ioc_eq_integral_Ioo,← he]
  exact setIntegral_mono_set hi (ae_of_all _ hn) (ae_of_all _ fun _ => @hsub _)

def discount (υ : ℝ) (s r : ℝ≥0) := exp (-(υ*((r:ℝ)-s)))

theorem discount_pos (υ : ℝ) (s r : ℝ≥0) : 0 < discount υ s r := exp_pos _

theorem discount_kernel {s r : ℝ≥0} (a υ q : ℝ) (hq : 0 ≤ q) :
    discount υ s r * lag a (r-q) =
      singular (υ - a^2/4) (r-q) * discount υ s q.toNNReal := by
  unfold discount lag singular
  rw [Real.coe_toNNReal _ hq,← mul_div_assoc,div_mul_eq_mul_div,← exp_add,← exp_add]
  congr 2
  ring

theorem quarter {a K υ : ℝ} (h : a^2/4 + 4*K^4 < υ) :
    K^2 * (1/(2*√(υ-a^2/4))) ≤ 1/4 := by
  have hd : 0 < υ-a^2/4 := by nlinarith [sq_nonneg (K^2)]
  have hh : 2*K^2 ≤ √(υ-a^2/4) := by
    rw [Real.le_sqrt (by positivity) hd.le]
    nlinarith
  rw [← mul_div_assoc,mul_one]
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  linarith

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a υ M : ℝ}

theorem noise_discounted (W : WhiteNoise P F) (β : Multiplier F s t) (Y : Trial P F s t a)
    (ha : 0 < a) (hr : r ∈ Icc s t) (hυ : a^2/4 + 4*(β.K:ℝ)^4 < υ) (hM : 0 ≤ M)
    (hY : ∀ q ∈ Icc s t, discount υ s q * ‖Y.state q‖^2 ≤ M) :
    discount υ s r * ‖noise W β Y ha hr‖^2 ≤ M/4 := by
  have hd : 0 < υ-a^2/4 := by nlinarith [sq_nonneg ((β.K:ℝ)^2)]
  let C := (β.K:ℝ)^2 * M
  have hc : 0 ≤ C := by unfold C; positivity
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ M/4)).mp
  rw [ENNReal.ofReal_mul (discount_pos _ _ _).le]
  refine (mul_le_mul_right (noise_bound W β Y ha hr) _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply le_trans (b := ENNReal.ofReal C *
    ∫⁻ q in Ioo (s:ℝ) (r:ℝ), ENNReal.ofReal (singular (υ-a^2/4) (r-q)))
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
    rw [← ENNReal.ofReal_mul (discount_pos _ _ _).le,← ENNReal.ofReal_mul hc,← mul_assoc,
      discount_kernel _ _ _ (s.property.trans hq.1.le)]
    apply ENNReal.ofReal_le_ofReal
    have hb := hY _ (Ioc_subset_Icc_self (of_lag hr.2 hq))
    calc
      _ = singular (υ-a^2/4) (r-q) * ((β.K:ℝ)^2 *
          (discount υ s q.toNNReal * ‖Y.state q.toNNReal‖^2)) := by ring
      _ ≤ singular (υ-a^2/4) (r-q) * C :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
          (by unfold singular; positivity)
      _ = _ := mul_comm _ _
  refine (mul_le_mul_right (singular_interval hd (show (s:ℝ) ≤ r from hr.1)) _).trans ?_
  rw [← ENNReal.ofReal_mul hc]
  apply ENNReal.ofReal_le_ofReal
  unfold C
  rw [mul_right_comm,show M/4 = 1/4*M by ring]
  exact mul_le_mul_of_nonneg_right (quarter hυ) hM

end SheTheorem.Linear
