module
public import SheTheorem.GridMartingale
public import Mathlib.Probability.Process.Kolmogorov

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace SheTheorem

def gaussianFourthConstant : ℝ≥0 :=
  (∫⁻ x : ℝ, ‖x‖ₑ ^ (4 : ℕ) ∂gaussianReal 0 1).toNNReal

private theorem coe_gaussianFourthConstant :
    (gaussianFourthConstant : ℝ≥0∞) = ∫⁻ x : ℝ, ‖x‖ₑ ^ (4 : ℕ) ∂gaussianReal 0 1 := by
  apply ENNReal.coe_toNNReal
  have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := (4 : ℝ≥0∞))
    (by norm_num) (by norm_num) (memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by norm_num))
  norm_num at h
  exact h.ne

theorem gaussianFourthMoment (v : ℝ≥0) :
    (∫⁻ x : ℝ, ‖x‖ₑ ^ (4 : ℕ) ∂gaussianReal 0 v) = gaussianFourthConstant * (v : ℝ≥0∞)^2 := by
  have hv : (gaussianReal 0 1).map (fun x : ℝ => √(v : ℝ) * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    simp [Real.sq_sqrt v.coe_nonneg]
  rw [← hv, lintegral_map (by fun_prop) (by fun_prop)]
  simp_rw [eNorm_mul, mul_pow]
  rw [lintegral_const_mul _ (by fun_prop), ← coe_gaussianFourthConstant, mul_comm]
  congr 1
  have hs : ‖√(v : ℝ)‖ₑ ^ 2 = (v : ℝ≥0∞) := by
    rw [Real.eNorm_eq_ofReal (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt v.coe_nonneg]
    simp
  calc
    _ = (‖√(v : ℝ)‖ₑ ^ 2)^2 := by ring
    _ = _ := by rw [hs]

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)

def WhiteNoise.cumulative (D : SpatialCell) (t : ℝ≥0) := W.value (D.rectangle 0 t)

theorem WhiteNoise.cumulative_fourth (D : SpatialCell) {s t : ℝ≥0} (hst : s ≤ t) :
    (∫⁻ ω, edist (W.cumulative D t ω) (W.cumulative D s ω)^ (4 : ℕ) ∂P) =
      gaussianFourthConstant * (volume D.carrier)^2 * edist t s ^ (2 : ℕ) := by
  let A := D.rectangle s t
  obtain ⟨v,hv,hlaw⟩ := W.marginal A
  have he : ∀ᵐ ω ∂P, edist (W.cumulative D t ω) (W.cumulative D s ω) = ‖W.value A ω‖ₑ := by
    filter_upwards [W.rectangle_split_ae D (s := 0) bot_le hst] with ω h
    simp [WhiteNoise.cumulative, eDist_eq_eNorm_sub, h, A]
  calc
    _ = ∫⁻ ω, ‖W.value A ω‖ₑ ^ (4 : ℕ) ∂P := lintegral_congr_ae (he.mono fun _ hh => congrArg (· ^ (4 : ℕ)) hh)
    _ = ∫⁻ x : ℝ, ‖x‖ₑ ^ (4 : ℕ) ∂gaussianReal 0 v := by
      rw [← hlaw, lintegral_map (by fun_prop) (W.measurable A)]
    _ = _ := by
      rw [gaussianFourthMoment]
      have ha : (v : ℝ≥0∞) = edist t s * volume D.carrier := by
        have hh : (v : ℝ≥0∞) = volume A.carrier := by
          rw [← ENNReal.ofReal_coe_nnreal, hv, Measure.real, ENNReal.ofReal_toReal A.finiteVolume]
        rw [hh]
        change volume (Ioc (s : ℝ) (t : ℝ) ×ˢ D.carrier) = _
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
        congr 1
        rw [edist_dist, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst))]
      rw [ha]
      ring

/-- The fourth-moment Kolmogorov condition on the original noise probability space. -/
theorem WhiteNoise.cumulative_kolmogorov (D : SpatialCell) :
    IsKolmogorovProcess (W.cumulative D) P 4 2
      (gaussianFourthConstant * (volume D.carrier).toNNReal^2) := by
  apply IsKolmogorovProcess.mk_of_secondCountableTopology (fun t => W.measurable _) _ (by norm_num)
    (by norm_num)
  intro s t
  norm_num only [ENNReal.rpow_ofNat, ENNReal.coe_mul, ENNReal.coe_pow,
    ENNReal.coe_toNNReal D.finiteVolume]
  rcases le_total t s with h | h
  · exact (W.cumulative_fourth D h).le
  · change (∫⁻ ω, edist (W.cumulative D s ω) (W.cumulative D t ω)^ (4 : ℕ) ∂P) ≤ _
    simp_rw [edist_comm (W.cumulative D s _) (W.cumulative D t _), edist_comm s t]
    exact (W.cumulative_fourth D h).le

end SheTheorem
