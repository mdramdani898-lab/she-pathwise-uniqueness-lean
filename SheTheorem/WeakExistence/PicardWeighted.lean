module
public import SheTheorem.WeakExistence.PicardDiscount

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {μ θ D M : ℝ} {H : SolutionField Ω}

theorem k_pos (hθ : 0 < θ) : 0 < k θ := by unfold k; positivity

theorem discount_noise (hθ : 0 < θ) (hμ : 0 ≤ μ) (hD : 0 ≤ D)
    (q : Site T) (W : WhiteNoise P F) (hh : PredictableField F H)
    (hd : HeatDomain P H 0 q.1.val q.2)
    (bound : ∀ p : Site T, weight θ μ p ^ 2 * (∫ ω, H p.1 ω p.2 ^ 2 ∂P) ≤ D) :
    weight θ μ q ^ 2 * ‖stochasticConvolution W hh hd‖ ^ 2 ≤ cost μ T * D * k θ := by
  rw [norm_sq_stochasticConvolution]
  apply discount_energy hθ hμ hD q true H bound hd
  intro z ω
  by_cases h : 0 < z.1
  · simp [heatEnergyDensity, delayedConvolutionKernel,h,mul_pow]
  · simp [heatEnergyDensity,delayedConvolutionKernel,convolutionKernel,h]

theorem discount_drift (hθ : 0 < θ) (hμ : 0 ≤ μ) (hD : 0 ≤ D)
    (q : Site T) (hh : PredictableField F H) (hen : Envelope P T μ M H) (hM : 0 ≤ M)
    (bound : ∀ p : Site T, weight θ μ p ^ 2 * (∫ ω, H p.1 ω p.2 ^ 2 ∂P) ≤ D)
    (v : Lp ℝ 2 P) (hv : (v : Ω → ℝ) =ᵐ[P] driftValue q.1 q.2 H) :
    weight θ μ q ^ 2 * ‖v‖^2 ≤ T * (cost μ T * D * k θ) := by
  have hi := (density_estimate hh hen hM q.1.property q.2).1
  have hj := hi.integral_prod_right.const_mul (q.1.val : ℝ)
  have hk := discount_energy hθ hμ hD q false H bound hi (fun _ _ => rfl)
  have he : ‖v‖^2 ≤ (q.1.val:ℝ) * ∫ z, density q.1 q.2 H z ∂volume.prod P := by
    rw [← (sq_integral v).2, integral_prod_symm _ hi, ← integral_const_mul]
    apply integral_mono_ae (sq_integral v).1 hj
    filter_upwards [hv,hi.prod_left_ae] with ω e hω
    rw [e]; exact (drift_jensen hh hω).2
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hk q.1.val.property).trans
    (mul_le_mul_of_nonneg_right q.1.property
      (mul_nonneg (mul_nonneg (cost_pos _ _).le hD) (k_pos hθ).le))

variable (B S : Source T) (U V : space P F 2 T 0 μ) (W : WhiteNoise P F)

/-- The Lipschitz prefactor is independent of the time discount. -/
def lipCost (B S : Source T) (μ : ℝ) :=
  2 * cost μ T * ((T:ℝ) * B.lip^2 + S.lip^2)

theorem discount_step (hθ : 0 < θ) (hμ : 0 ≤ μ) (q : Site T) :
    (weight θ μ q *
      ‖step B S W hμ U q.1.property q.2 - step B S W hμ V q.1.property q.2‖)^2 ≤
      lipCost B S μ * k θ * ‖reweight θ U - reweight θ V‖^2 := by
  have hb := discount_drift hθ hμ (by positivity : 0 ≤ B.lip^2 *
    ‖reweight θ U - reweight θ V‖^2) q (B.predictable_sub U V)
    (B.difference_envelope U V) (by positivity) (weighted_source B U V θ)
    _ (B.deterministic_sub U V hμ q.1.property q.2)
  have hd := (heatDomain_of_exponential_secondMoment
    (S.predictable_sub U V) (s := 0) (r := q.1.val) (P := P) bot_le q.2
    (M := S.lip^2 * ‖U - V‖^2) (a := 2*μ) (by positivity)
    (fun t ht => S.difference_envelope U V t (ht.2.le.trans q.1.property))).1
  have hs := discount_noise hθ hμ (by positivity : 0 ≤ S.lip^2 *
    ‖reweight θ U - reweight θ V‖^2) q W (S.predictable_sub U V) hd
    (weighted_source S U V θ)
  have hn (u v : Lp ℝ 2 P) : ‖u + v‖ ^ 2 ≤ 2*(‖u‖^2 + ‖v‖^2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans ?_
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  unfold step
  rw [add_sub_add_comm, S.noise_sub U V W hμ q.1.property hd, mul_pow]
  refine (mul_le_mul_of_nonneg_left (hn _ _) (sq_nonneg _)).trans ?_
  unfold lipCost
  convert mul_le_mul_of_nonneg_left (add_le_add hb hs) (by norm_num : (0:ℝ) ≤ 2) using 1 <;> ring

theorem exists_discount (μ : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ lipCost B S μ * k θ ≤ 1/4 := by
  have h : Tendsto (fun θ => lipCost B S μ * k θ) atTop (𝓝 0) := by
    simpa only [mul_zero] using k_tendsto.const_mul (lipCost B S μ)
  exact ((eventually_gt_atTop (0:ℝ)).and
    (h.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)))).exists

end SheTheorem.Picard
