module
public import SheTheorem.Linear.Abel
public import SheTheorem.Linear.ResidualEnergy

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear
open WeightedConvolution

namespace Abel
variable {s t r a B M : ℝ} {h : PositiveExponent} {f : ℝ → ℝ}

theorem radius_sq (h : PositiveExponent) :
    (radius h : ℝ)^2 * √h.val = 1/4 := by
  change ((1/2:ℝ)*h.val ^ (-(1/4):ℝ))^2 * √h.val = _
  rw [mul_pow,← Real.rpow_mul_natCast h.property.le,Real.sqrt_eq_rpow,mul_assoc,
    ← Real.rpow_add h.property]
  norm_num

theorem lag_le (htilt : exp (a^2*h.val/4) ≤ √π) {u : ℝ} (hp : 0 < u) (hu : u ≤ h.val) :
    lag a u * 2 ≤ (√u)⁻¹ := by
  have hl : exp (a^2*u/4) ≤ √π := (exp_le_exp.mpr (by gcongr)).trans htilt
  rw [lag,Real.sqrt_mul pi_pos.le,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hs := Real.sqrt_pos.mpr hp
  field_simp
  linarith

/-- Sharp absorption on every prefix, with the residual integral allowed
to run to the right endpoint of the full block. -/
theorem absorb (hs : s ≤ r) (hr : r ≤ t) (hw : t-s ≤ h.val)
    (htilt : exp (a^2*h.val/4) ≤ √π) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hm : Measurable f) (hn : ∀ q, 0 ≤ f q) (hb : ∀ q ∈ Ioo s t, f q ≤ M)
    (hi : IntegrableOn f (Ioo s t)) :
    (∫⁻ q in Ioo s r, ENNReal.ofReal (lag a (r-q)) *
      (2*(ENNReal.ofReal ((radius h:ℝ)^2*B) + ENNReal.ofReal (f q)))) ≤
      ENNReal.ofReal (B/2 + 2 * √(M * ∫ q in Ioo s t, f q)) := by
  let b := (radius h:ℝ)^2 * B
  have hb₀ : 0 ≤ b := by unfold b; positivity
  have hsub : Ioo s r ⊆ Ioo s t := Ioo_subset_Ioo le_rfl hr
  have he := invSqrt_lag_interval hs le_rfl
  have hk := he.1.mul_const b
  have hf := term_int hs hm hn (fun q hq => hb q (hsub hq))
  let g (q : ℝ) := (√(r-q))⁻¹ * b + term r f q
  have hg : IntegrableOn g (Ioo s r) := hk.add hf
  have hp (q) : 0 ≤ g q := add_nonneg (by positivity) (mul_nonneg (by positivity) (hn _))
  refine le_trans (b := ∫⁻ q in Ioo s r, ENNReal.ofReal (g q)) (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
    rw [← ENNReal.ofReal_add hb₀ (hn q),← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (lag_nonneg _ _),← mul_assoc]
    apply ENNReal.ofReal_le_ofReal
    change _ ≤ (√(r-q))⁻¹ * b + (√(r-q))⁻¹ * f q
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_right (lag_le htilt (sub_pos.mpr hq.2) (by linarith [hq.1]))
      (add_nonneg hb₀ (hn q))
  rw [← ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hp)]
  apply ENNReal.ofReal_le_ofReal
  unfold g
  erw [integral_add hk hf,integral_mul_const,he.2,sub_self,Real.sqrt_zero,sub_zero]
  apply add_le_add
  · have hl := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (show r-s ≤ h.val by linarith))
      hb₀
    refine le_trans (show 2 * √(r-s) * b ≤ 2 * √h.val * b by linarith) ?_
    unfold b
    nlinarith only [congrArg (· * B) (radius_sq h)]
  have hl := bound hs hm hn (hi.mono_set hsub) (fun q hq => hb q (hsub hq))
  have hu := setIntegral_mono_set hi (ae_of_all _ hn) (ae_of_all _ fun _ => @hsub _)
  have ht : 0 ≤ M * ∫ q in Ioo s t, f q := mul_nonneg hM (integral_nonneg hn)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt ht]
  exact hl.trans (by nlinarith [mul_le_mul_of_nonneg_left hu hM])

end Abel
end SheTheorem.Linear
