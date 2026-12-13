module
public import SheTheorem.Linear.LinearEstimate

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear
open WeightedConvolution

namespace Residual

def scale (γ : ℝ) (h : PositiveExponent) := h.val ^ (2*γ)

theorem scale_pos (γ : ℝ) (h : PositiveExponent) : 0 < scale γ h :=
  Real.rpow_pos_of_pos h.property _

theorem radius_scale (h : PositiveExponent) (γ : ℝ) :
    ((2:ℝ) * radius h) ^ (4*γ) * h.val ^ γ = 1 := by
  have e : (2:ℝ) * radius h = h.val ^ (-(1/4):ℝ) := by
    change 2 * (1/2 * _) = _
    ring
  rw [e,← Real.rpow_mul h.property.le,← Real.rpow_add h.property,show
    -(1/4:ℝ) * (4*γ) + γ = 0 by ring,Real.rpow_zero]

theorem clip_bound {A D γ J B : ℝ} (hg : γ ∈ Icc (3/4:ℝ) 1) (_hJ : 0 ≤ J)
    (hb : 1 ≤ B) (hA : |A| ≤ B) (hj : |A| ≤ J * |D| ^ γ) (h : PositiveExponent) :
    (A - ratio (radius h) A D * D)^2 / scale γ h ≤ (16 * J^4 * B)^2 := by
  have hp := scale_pos γ h
  have hg₀ : 0 < γ := by linarith [hg.1]
  by_cases hD : D = 0
  · subst D
    rw [abs_zero,Real.zero_rpow hg₀.ne',mul_zero] at hj
    simp [abs_nonpos_iff.mp hj,sq_nonneg]
  by_cases he : |A/D| ≤ radius h
  · rw [ratio_exact _ hD he]; simp [sq_nonneg]
  have hβ := lt_of_not_ge he
  have hA₀ : 0 < |A| := abs_pos.mpr (by
    intro hz; rw [hz,zero_div,abs_zero] at hβ; exact (radius h).property.not_gt hβ)
  have hD₀ := abs_pos.mpr hD
  have h₁ : |A/D|^(4*γ) * |A| ≤ J^4 * B := by
    have hl : |A|^(4*γ-3) ≤ B := by
      calc
        _ ≤ B^(4*γ-3) := Real.rpow_le_rpow hA₀.le hA (by linarith [hg.1])
        _ ≤ B^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hb (by linarith [hg.2])
        _ = _ := Real.rpow_one _
    have hd : |A| / |D|^γ ≤ J := (div_le_iff₀ (Real.rpow_pos_of_pos hD₀ _)).mpr hj
    have hid : |A/D|^(4*γ) * |A| = (|A| / |D|^γ)^4 * |A|^(4*γ-3) := by
      rw [abs_div,Real.div_rpow hA₀.le hD₀.le,div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,
        ← Real.rpow_mul_natCast hD₀.le,← Real.rpow_natCast |A| 4,← Real.rpow_add hA₀]
      push_cast
      rw [show (4:ℝ) + (4*γ-3) = 4*γ+1 by ring,Real.rpow_add_one hA₀.ne',mul_comm γ 4]
    rw [hid]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hd 4) hl (by positivity) (by positivity)
  have h₂ : |A| ≤ 16 * J^4 * B * h.val ^ γ := by
    have h₀ : 0 ≤ 4*γ := by positivity
    have heq : (2:ℝ)^(4*γ) ≤ 16 := by
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (show 4*γ ≤ 4 by linarith [hg.2])).trans_eq ?_
      norm_num
    calc
      _ = ((2:ℝ) * radius h)^(4*γ) * |A| * h.val^γ := by
        rw [mul_right_comm,radius_scale,one_mul]
      _ ≤ (2 * |A/D|)^(4*γ) * |A| * h.val^γ := by
        have := h.property
        gcongr
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg _),mul_assoc _ _ |A|,mul_assoc 16]
        exact mul_le_mul_of_nonneg_right (mul_le_mul heq h₁ (by positivity) (by norm_num))
          (Real.rpow_nonneg h.property.le _)
  rw [div_le_iff₀ hp,scale,mul_comm 2 γ,Real.rpow_mul h.property.le,Real.rpow_two,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((residual_bound _ _ _).trans h₂) _

theorem eventually_exact {ι : Type*} {l : Filter ι} {h : ι → PositiveExponent}
    (ht : Tendsto (fun i => (h i).val) l (𝓝 0)) (A D : ℝ) (hD : D = 0 → A = 0) :
    ∀ᶠ i in l, A - ratio (radius (h i)) A D * D = 0 := by
  by_cases hd : D = 0
  · simp [hd,hD hd]
  have hi := tendsto_nhdsWithin_iff.mpr
    (show Tendsto (fun i => (h i).val) l (𝓝 0) ∧ ∀ᶠ i in l, (h i).val ∈ Ioi (0:ℝ)
      from ⟨ht,Eventually.of_forall fun i => (h i).property⟩)
  have hu := (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1/4:ℝ) < 0)).comp hi
  filter_upwards [hu.eventually (eventually_ge_atTop (2 * |A/D|))] with i hi
  apply ratio_exact _ hd
  change |A/D| ≤ 1/2 * ((h i).val ^ (-(1/4):ℝ))
  change 2 * |A/D| ≤ (h i).val ^ (-(1/4):ℝ) at hi
  linarith

end Residual
end SheTheorem.Linear
