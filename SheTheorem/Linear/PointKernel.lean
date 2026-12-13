module
public import SheTheorem.Linear.SmoothLimit

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear.Point
open WeightedConvolution

variable {a δ : ℝ}

private theorem gauss_weight (ha : 0 < a) (hd : 0 < δ) (x u z : ℝ) (hu : |u-x| ≤ 1) :
    exp (-((u-z)^2)/(4*δ)) ≤ exp (a*(2+|x|) + a^2*δ) * stabilityWeight a z := by
  have hz : √(1+z^2) ≤ 2 + |x| + |u-z| := by
    have h : √(1+z^2) ≤ 1+|z| := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,by nlinarith [sq_abs z,abs_nonneg z]⟩
    have h₁ := abs_sub_le u x 0
    have h₂ := abs_sub_le 0 u z
    simp only [sub_zero,zero_sub,abs_neg] at h₁ h₂
    linarith
  rw [stabilityWeight,← exp_add,exp_le_exp]
  have hy : a * |u-z| ≤ a^2*δ + (u-z)^2/(4*δ) := by
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < 4*δ)]
    nlinarith [sq_nonneg (|u-z|-2*a*δ),sq_abs (u-z)]
  rw [neg_div]
  linarith [mul_le_mul_of_nonneg_left hz ha.le]

theorem polynomial (hd : 0 < δ) (v : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, |v*y^2| * heatKernel δ y ≤ C * exp (-(y^2)/(4*δ)) := by
  refine ⟨|v| * (4*δ) * (√(2*π*δ))⁻¹,by positivity,fun y => ?_⟩
  let b := y^2/(4*δ)
  have hb : y^2 ≤ 4*δ * exp b := by
    rw [mul_comm,← div_le_iff₀ (by positivity : 0 < 4*δ)]
    exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp b)
  rw [abs_mul,abs_of_nonneg (sq_nonneg y)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
    (heatKernel_nonneg _ _)).trans_eq ?_
  rw [heatKernel,ite_eq_left hd,show -(y^2)/(4*δ) = b + -(y^2)/(2*δ) by unfold b; ring,
    exp_add]
  ring

/-- A common integrable spatial envelope, locally uniform in the observation point. -/
theorem envelope (ha : 0 < a) (hd : 0 < δ) (x : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, |u-x| ≤ 1 → ∀ z,
      ‖heatKernel δ (u-z)‖ ≤ C * stabilityWeight a z ∧
      ‖kernelD δ (u-z)‖ ≤ C * stabilityWeight a z ∧
      ‖kernelDD δ (u-z)‖ ≤ C * stabilityWeight a z := by
  obtain ⟨B,hB,hb⟩ := polynomial hd 1
  let A := (√(2*π*δ))⁻¹
  let D := exp (a*(2+|x|) + a^2*δ)
  have hA : 0 ≤ A := by unfold A; positivity
  have hD : 0 ≤ D := (exp_pos _).le
  refine ⟨(A + (A+B)/δ + (B/δ^2 + A/δ))*D,by positivity,fun u hu z => ?_⟩
  let y := u-z
  let p := heatKernel δ y
  let L := D * stabilityWeight a z
  have hl : 0 ≤ L := mul_nonneg hD (stabilityWeight_pos _ _).le
  have hp : 0 ≤ p := heatKernel_nonneg _ _
  have h : exp (-(y^2)/(4*δ)) ≤ L := gauss_weight ha hd x u z hu
  have h₁ : p ≤ A * L := by
    unfold p
    rw [heatKernel,ite_eq_left hd]
    refine mul_le_mul_of_nonneg_left (le_trans (exp_le_exp.mpr ?_) h) hA
    rw [neg_div,neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))
  have h₂ : y^2 * p ≤ B * L := by
    simpa only [one_mul,abs_of_nonneg (sq_nonneg y)] using
      (hb y).trans (mul_le_mul_of_nonneg_left h hB)
  have h₃ : |y| * p ≤ (A+B)*L := by
    have hy : |y| ≤ 1+y^2 := by nlinarith [sq_abs y,sq_nonneg (|y|-1)]
    nlinarith [mul_le_mul_of_nonneg_right hy hp]
  rw [mul_assoc]
  let E := (A + (A+B)/δ + (B/δ^2 + A/δ))
  change ‖p‖ ≤ E*L ∧ ‖-(y/δ)*p‖ ≤ E*L ∧ ‖(y^2/δ^2-1/δ)*p‖ ≤ E*L
  rw [norm_mul,norm_mul,Real.norm_of_nonneg hp,norm_neg,Real.norm_eq_abs,abs_div,abs_of_pos hd]
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_right ?_ hl),?_,?_⟩
  · unfold E; exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · rw [div_mul_eq_mul_div]
    refine (div_le_div_of_nonneg_right h₃ hd.le).trans ?_
    rw [← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left hA).trans
      (le_add_of_nonneg_right (by positivity))) hl
  · refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) hp).trans ?_
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ y^2/δ^2),
      Real.norm_of_nonneg (by positivity : 0 ≤ 1/δ),add_mul,div_mul_eq_mul_div,
      div_mul_eq_mul_div,one_mul]
    refine (add_le_add (div_le_div_of_nonneg_right h₂ (sq_nonneg _))
      (div_le_div_of_nonneg_right h₁ hd.le)).trans ?_
    rw [← div_mul_eq_mul_div,← div_mul_eq_mul_div,← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hl

end SheTheorem.Linear.Point
