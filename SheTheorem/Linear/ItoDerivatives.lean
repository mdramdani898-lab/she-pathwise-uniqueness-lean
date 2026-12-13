module
public import SheTheorem.Linear.PointTest

@[expose] public section
open MeasureTheory Set Filter Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear.Ito
open WeightedConvolution Point

variable {a δ : ℝ} {f k : ℝ → ℝ}

theorem gaussian (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖kernelD δ z‖ ≤ C * heatKernel (2*δ) z ∧
      ‖kernelDD δ z‖ ≤ C * heatKernel (2*δ) z := by
  obtain ⟨B,hB,hb⟩ := Point.polynomial hd 1
  let A := (√(2*π*δ))⁻¹
  let D := √(2*π*(2*δ))
  have hA : 0 ≤ A := by unfold A; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨((A+B)/δ + (B/δ^2 + A/δ))*D,by positivity,fun y => ?_⟩
  let p := heatKernel δ y
  let L := exp (-(y^2)/(4*δ))
  have hl : 0 ≤ L := (exp_pos _).le
  have hp : 0 ≤ p := heatKernel_nonneg _ _
  have h₁ : p ≤ A * L := by
    unfold p
    rw [heatKernel,ite_eq_left hd]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hA
    rw [neg_div,neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))
  have h₂ : y^2 * p ≤ B * L := by
    simpa only [one_mul,abs_of_nonneg (sq_nonneg y)] using hb y
  have h₃ : |y| * p ≤ (A+B)*L := by
    have hy : |y| ≤ 1+y^2 := by nlinarith [sq_abs y,sq_nonneg (|y|-1)]
    nlinarith [mul_le_mul_of_nonneg_right hy hp]
  have he : D * heatKernel (2*δ) y = L := by
    rw [heatKernel,ite_eq_left (by positivity : 0 < 2*δ),← mul_assoc,mul_inv_cancel₀ hD.ne',
      one_mul,show 2*(2*δ) = 4*δ by ring]
  rw [mul_assoc,he]
  rw [kernelD,kernelDD,norm_mul,norm_mul,Real.norm_of_nonneg hp,norm_neg,Real.norm_eq_abs,
    abs_div,abs_of_pos hd]
  constructor
  · rw [div_mul_eq_mul_div]
    refine (div_le_div_of_nonneg_right h₃ hd.le).trans ?_
    rw [← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hl
  · refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) hp).trans ?_
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ y^2/δ^2),
      Real.norm_of_nonneg (by positivity : 0 ≤ 1/δ),add_mul,div_mul_eq_mul_div,
      div_mul_eq_mul_div,one_mul]
    refine (add_le_add (div_le_div_of_nonneg_right h₂ (sq_nonneg _))
      (div_le_div_of_nonneg_right h₁ hd.le)).trans ?_
    rw [← div_mul_eq_mul_div,← div_mul_eq_mul_div,← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hl

theorem convolution_mem (ha : 0 < a) (hd : 0 < δ) (hm : Measurable f)
    (hf : MemLp f 2 (spatialMeasure a)) (hk : Continuous k)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z, ‖k z‖ ≤ C * heatKernel (2*δ) z) :
    MemLp (fun x => ∫ y, k (x-y) * f y) 2 (spatialMeasure a) := by
  have hp : 0 < 2 * δ := by positivity
  have hi := heatAverage_L2_pos ha.le hp hm.norm hf.norm
  have he : Measurable (fun p : ℝ × ℝ => k (p.1-p.2) * f p.2) :=
    (hk.measurable.comp (measurable_fst.sub measurable_snd)).mul (hm.comp measurable_snd)
  apply hi.2.1.of_le_mul (c := C) (he.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
  filter_upwards [hi.1] with x hx
  rw [heatAverage_eq_sub _ hp]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) hC)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hx.const_mul _) (Eventually.of_forall fun y => ?_)
  rw [norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

theorem heat_derivatives_mem (ha : 0 < a) (hd : 0 < δ) (hm : Measurable f)
    (hf : MemLp f 2 (spatialMeasure a)) :
    MemLp (deriv (heatAverage f δ)) 2 (spatialMeasure a) ∧
    MemLp (deriv (deriv (heatAverage f δ))) 2 (spatialMeasure a) := by
  obtain ⟨C,hC,h⟩ := gaussian hd
  exact ⟨(convolution_mem ha hd hm hf (continuous_kernelD hd) hC (fun z => (h z).1)).ae_eq
      (Eventually.of_forall fun x => (first_derivative ha hd hf x).deriv.symm),
    (convolution_mem ha hd hm hf (continuous_kernelDD hd) hC (fun z => (h z).2)).ae_eq
      (Eventually.of_forall fun x => (second_derivative ha hd hf x).deriv.symm)⟩

end SheTheorem.Linear.Ito
