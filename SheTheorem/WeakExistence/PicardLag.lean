module
public import SheTheorem.WeakExistence.PicardFixedPoint
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace SheTheorem.Picard

/-- The two lag kernels in the weighted estimate of Lemma 2.50. -/
def lag (θ u : ℝ) := (1 + (Real.sqrt u)⁻¹) * Real.exp (-(θ*u))

def k (θ : ℝ) := 1/θ + Real.sqrt (Real.pi/θ)

theorem k_tendsto : Tendsto k atTop (𝓝 0) := by
  have h : Tendsto (fun θ : ℝ => θ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  unfold k
  simpa [div_eq_mul_inv] using h.add ((h.const_mul Real.pi).sqrt)

theorem lag_nonneg (θ u : ℝ) : 0 ≤ lag θ u := by unfold lag; positivity

theorem lag_mass {θ : ℝ} (hθ : 0 < θ) :
    IntegrableOn (lag θ) (Ioi 0) volume ∧ (∫ u in Ioi 0, lag θ u) = k θ := by
  have h1 : (∫ u in Ioi (0:ℝ), Real.exp (-(θ*u))) = 1/θ := by
    simpa using Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) zero_lt_one hθ
  have h2 : (∫ u in Ioi (0:ℝ), (Real.sqrt u)⁻¹ * Real.exp (-(θ*u))) =
      Real.sqrt (Real.pi/θ) := by
    refine Eq.trans (integral_congr_ae ?_) ((Real.integral_rpow_mul_exp_neg_mul_Ioi
      (by norm_num : (0:ℝ) < 1/2) hθ).trans ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [show (1/2:ℝ)-1 = -(1/2:ℝ) by norm_num,Real.rpow_neg (le_of_lt hu),Real.sqrt_eq_rpow]
    · rw [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity),
        show (1/θ)*Real.pi = Real.pi/θ by ring]
  have hi : IntegrableOn (fun u => Real.exp (-(θ*u))) (Ioi 0) volume := by
    by_contra h
    exact (show (0:ℝ) < 1/θ by positivity).ne (by rw [← h1,integral_undef h])
  have hj : IntegrableOn (fun u => (Real.sqrt u)⁻¹ * Real.exp (-(θ*u))) (Ioi 0) volume := by
    by_contra h
    exact (show 0 < Real.sqrt (Real.pi/θ) by positivity).ne (by rw [← h2,integral_undef h])
  unfold lag
  simp only [add_mul,one_mul]
  exact ⟨hi.add hj, by rw [integral_add hi hj,h1,h2]; rfl⟩

theorem lag_bound {θ r : ℝ} (hθ : 0 < θ) (hr : 0 ≤ r) :
    IntegrableOn (fun u => lag θ (r-u)) (Ioo 0 r) volume ∧
      (∫ u in Ioo 0 r, lag θ (r-u)) ≤ k θ := by
  obtain ⟨hi,he⟩ := lag_mass hθ
  have hs : Ioo 0 r ⊆ Ioi 0 := fun _ h => h.1
  have ha := (intervalIntegrable_iff_integrableOn_Ioo_of_le hr).mpr (hi.mono_set hs)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hr).mp ?_,?_⟩
  · simpa only [sub_zero,sub_self] using (ha.comp_sub_left r).symm
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_comp_sub_left (lag θ),sub_self,sub_zero,
    intervalIntegral.integral_of_le hr, integral_Ioc_eq_integral_Ioo, ← he]
  exact setIntegral_mono_set hi (ae_of_all _ (lag_nonneg θ)) (ae_of_all _ fun _ => @hs _)

end SheTheorem.Picard
