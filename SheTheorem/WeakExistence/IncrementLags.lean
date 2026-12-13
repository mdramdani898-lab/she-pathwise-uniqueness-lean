module
public import SheTheorem.WeakExistence.KernelIncrement
public import SheTheorem.WeakExistence.TenDifference

@[expose] public section
open MeasureTheory Set Real Filter
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard
variable {a b s t x R μ δ : ℝ} {T : ℝ≥0}

def tiltCost (μ R : ℝ) (T : ℝ≥0) := exp (2*μ*R + (2*μ)^2*(2*T)) / √π
theorem tiltCost_pos (μ R : ℝ) (T : ℝ≥0) : 0 < tiltCost μ R T := by unfold tiltCost; positivity

theorem tilted_kernel (hμ : 0 ≤ μ) (hx : |x| ≤ R)
    (ha : 0 < a) (ht : t ∈ Icc a (8*T : ℝ)) :
    let g (y : ℝ) := heatKernel t (x-y)^2 * exp (2*μ*|y|)
    Integrable g volume ∧ (∫ y, g y) ≤ tiltCost μ R T * (√a)⁻¹ := by
  have ht0 := ha.trans_le ht.1
  let g (y : ℝ) := heatKernel t (x-y)^2 * exp (2*μ*|y|)
  have hh (d : ℝ) (hd : |d| ≤ 2*μ) :
      Integrable (fun y => heatKernel t (x-y)^2 * exp (d*y)) volume ∧
      (∫ y, heatKernel t (x-y)^2 * exp (d*y)) ≤ tiltCost μ R T * (√a)⁻¹ / 2 := by
    obtain ⟨hi,he⟩ := heatKernel_exp_tilt (half_pos ht0) d x
    simp only [heatKernel_sq_half ht0,mul_assoc]
    refine ⟨hi.const_mul _,?_⟩
    rw [integral_const_mul,he,Real.sqrt_mul pi_pos.le]
    have h1 : d*x ≤ 2*μ*R := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    have h2 : d^2 ≤ (2*μ)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
    have h3 : d*x + d^2*(t/2)/2 ≤ 2*μ*R + (2*μ)^2*(2*T) := by
      nlinarith only [h1,mul_le_mul h2 ht.2 ht0.le (sq_nonneg (2*μ))]
    unfold tiltCost
    refine le_trans (mul_le_mul (inv_anti₀ (by positivity : 0 < 2*(√π*√a))
      (by gcongr; exact ht.1 : 2*(√π*√a) ≤ 2*(√π*√t))) (exp_le_exp.mpr h3)
      (exp_pos _).le (by positivity)) ?_
    exact le_of_eq (by ring)
  obtain ⟨hi,hi'⟩ := hh (2*μ) (abs_of_nonneg (by positivity)).le
  obtain ⟨hj,hj'⟩ := hh (-(2*μ)) (by rw [abs_neg,abs_of_nonneg (by positivity)])
  have hg : Measurable g :=
    (((continuous_heatKernel ht0).measurable.comp (measurable_const.sub measurable_id)).pow_const 2).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul continuous_abs.measurable))
  have hl (y) : g y ≤ heatKernel t (x-y)^2 * exp (2*μ*y) + heatKernel t (x-y)^2 * exp (-(2*μ)*y) := by
    unfold g
    rcases le_total 0 y with h|h
    · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (by positivity)
    rw [abs_of_nonpos h,mul_neg,← neg_mul]; exact le_add_of_nonneg_left (by positivity)
  have hgi := (hi.add hj).mono' hg.aestronglyMeasurable (Eventually.of_forall fun y => by
    rw [Real.norm_of_nonneg (show 0 ≤ g y by unfold g; positivity)]; exact hl y)
  refine ⟨hgi,(integral_mono hgi (hi.add hj) hl).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi hj]
  linarith only [hi',hj']

def longLag (s δ : ℝ) := (Ioo 0 (s-δ)).indicator
  (fun u => δ * (s-u)^(-(3/2):ℝ))

theorem longLag_int (s : ℝ) (hδ : 0 < δ) :
    Integrable (longLag s δ) volume ∧ (∫ u, longLag s δ u) ≤ 2 * √δ := by
  by_cases hs : 0 ≤ s-δ
  · have hd : 0 ∉ uIcc (s-(s-δ)) (s-0) := by
      rw [uIcc_of_le (by linarith)]; exact fun h => by linarith [h.1]
    have hi := intervalIntegral.intervalIntegrable_rpow (μ := volume)
      (r := -(3/2:ℝ)) (Or.inr hd)
    have hh : IntervalIntegrable (fun u => (s-u)^(-(3/2):ℝ)) volume 0 (s-δ) := by
      simpa only [sub_sub_cancel] using (hi.comp_sub_left s).symm
    refine ⟨(integrable_indicator_iff measurableSet_Ioo).mpr
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le hs).mp hh).const_mul _),?_⟩
    rw [longLag,integral_indicator measurableSet_Ioo,integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hs,
      intervalIntegral.integral_comp_sub_left (fun u => u^(-(3/2):ℝ)),
      integral_rpow (Or.inr ⟨by norm_num,hd⟩),sub_sub_cancel,sub_zero,
      show -(3/2:ℝ)+1 = -(1/2) by norm_num,rpow_neg hδ.le,← sqrt_eq_rpow]
    have he : δ * (√δ)⁻¹ = √δ := by rw [← div_eq_mul_inv,div_eq_iff (by positivity),mul_self_sqrt hδ.le]
    nlinarith only [he,mul_nonneg hδ.le (rpow_nonneg (show 0 ≤ s by linarith) (-(1/2:ℝ)))]
  simp only [longLag,Ioo_eq_empty_of_le (le_of_not_ge hs),indicator_empty,
    integral_zero]
  exact ⟨integrable_zero .., by positivity⟩

def nearLag (b s : ℝ) := (Ioo b s).indicator (fun u => (√(s-u))⁻¹)

theorem nearLag_int (hδ : 0 < δ) (hb : b ≤ s) (hs : s-b ≤ 2*δ) :
    Integrable (nearLag b s) volume ∧ (∫ u, nearLag b s u) ≤ 4 * √δ := by
  obtain ⟨hi,he⟩ := invSqrt_lag_interval hb (le_refl s)
  refine ⟨(integrable_indicator_iff measurableSet_Ioo).mpr hi,?_⟩
  rw [nearLag,integral_indicator measurableSet_Ioo,he,sub_self,sqrt_zero,sub_zero]
  have hh : √(s-b) ≤ 2*√δ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (sub_nonneg.mpr hb),mul_pow,sq_sqrt hδ.le]; linarith
  linarith

end SheTheorem.Picard
