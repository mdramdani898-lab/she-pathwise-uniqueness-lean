module
public import SheTheorem.WeakExistence.PicardHorizon

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {θ μ : ℝ}

omit [IsProbabilityMeasure P] in
theorem norm_reweight_le (ψ : ℝ) (U : space P F 2 T θ μ) :
    ‖reweight ψ U‖ ≤ Real.exp (|θ-ψ| * T/2) * ‖U‖ := by
  change ‖(reweight ψ U).val‖ ≤ _
  apply lp.norm_le_of_forall_le (by positivity)
  intro q
  rw [reweight_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul _ (lp.norm_apply_le_norm ENNReal.top_ne_zero U.val q)
    (norm_nonneg _) (by positivity)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul (le_abs_self _) q.1.property q.1.val.property (abs_nonneg _)) (by norm_num))

omit [IsProbabilityMeasure P] in
theorem weighted_moment (U : space P F 2 T 0 μ) (θ : ℝ) (q : Site T) :
    weight θ μ q^2 * (∫ ω, rep U q.1 ω q.2 ^ 2 ∂P) ≤ ‖reweight θ U‖^2 := by
  have hv : ((reweight θ U).val q : Ω → ℝ) =ᵐ[P] fun ω => weight θ μ q * rep U q.1 ω q.2 := by
    rw [reweight_apply,weight_ratio 0]
    filter_upwards [Lp.coeFn_smul (Real.exp ((0-θ)*q.1.val/2)) (U.val q),rep_ae U q]
      with ω e e'
    simp only [e,Pi.smul_apply,smul_eq_mul,e',mul_assoc]
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm
    ENNReal.top_ne_zero (reweight θ U).val q) 2)
  rw [← integral_const_mul,← (sq_integral _).2]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [hv] with ω e
  rw [e,mul_pow]

theorem weighted_growth (A : Source T) (U : space P F 2 T 0 μ) (hθ : 0 < θ)
    (hμ : 0 ≤ μ) (q : Site T) :
    weight θ μ q ^ 2 * (∫ ω, A.field U q.1 ω q.2 ^ 2 ∂P) ≤
      2 * (A.C:ℝ)^2 * (4 + ‖reweight θ U‖^2) := by
  have hi : Integrable (fun ω => rep U q.1 ω q.2 ^ 2) P :=
    (memLp_two_iff_integrable_sq (memLp_rep U q).aestronglyMeasurable).mp (memLp_rep U q)
  have hi' : Integrable (fun ω => 4 + rep U q.1 ω q.2 ^ 2) P := (integrable_const _).add hi
  have hb (ω : Ω) : A.field U q.1 ω q.2 ^ 2 ≤ 2 * (A.C : ℝ)^2 * (4 + rep U q.1 ω q.2 ^ 2) := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (A.growth _ q.1.property q.2 _) 2).trans ?_
    rw [mul_pow, mul_comm 2, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith [sq_nonneg (2 - |rep U q.1 ω q.2|), sq_abs (rep U q.1 ω q.2)]
  have hh := integral_mono (A.envelope U hμ _ q.1.property q.2).1
    (hi'.const_mul (2*(A.C:ℝ)^2)) hb
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
  rw [integral_const_mul, integral_add (integrable_const _) hi, integral_const,
    probReal_univ,one_smul,mul_left_comm,mul_add (weight _ _ _ ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add _ (weighted_moment U θ q)
  have hw : weight θ μ q ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    rw [neg_mul,neg_div]
    exact sub_nonpos.mpr (le_trans (neg_nonpos.mpr (by positivity)) (by positivity))
  nlinarith [pow_le_pow_left₀ (weight_pos θ μ q).le hw 2]

def growthCost (C : ℝ≥0) (μ : ℝ) (T : ℝ≥0) :=
  4 * cost μ T * ((T:ℝ) + 1) * (C:ℝ)^2

variable (B S : Source T) (W : WhiteNoise P F) (U : space P F 2 T 0 μ)

theorem weighted_image (hC : S.C = B.C) (hθ : 0 < θ) (hμ : 0 ≤ μ) (q : Site T) :
    (weight θ μ q * ‖step B S W hμ U q.1.property q.2‖)^2 ≤
      growthCost B.C μ T * k θ * (4 + ‖reweight θ U‖^2) := by
  have hd : ((B.deterministic U hμ q.1.property q.2) : Ω → ℝ) =ᵐ[P]
      driftValue q.1 q.2 (B.field U) :=
    (B.deterministic_domain U hμ q.1.property q.2).2.coeFn_toLp
  have hb := discount_drift hθ hμ (D := 2*(B.C:ℝ)^2*(4+‖reweight θ U‖^2))
    (by positivity) q (B.predictable U) (B.envelope U hμ) (by positivity)
    (weighted_growth B U hθ hμ) _ hd
  have hs := discount_noise hθ hμ (D := 2*(S.C:ℝ)^2*(4+‖reweight θ U‖^2))
    (by positivity) q W (S.predictable U) (S.domain U hμ q.1.property q.2)
    (weighted_growth S U hθ hμ)
  rw [hC] at hs
  have hn (u v : Lp ℝ 2 P) : ‖u + v‖ ^ 2 ≤ 2*(‖u‖^2 + ‖v‖^2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans ?_
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  unfold step Source.noise growthCost
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (hn _ _) (sq_nonneg _)).trans ?_
  convert mul_le_mul_of_nonneg_left (add_le_add hb hs) (by norm_num : (0:ℝ) ≤ 2) using 1 <;> ring

theorem fixed_uniform (I : space P F 2 T 0 μ) (hC : S.C = B.C) (hθ : 0 < θ)
    (hμ : 0 ≤ μ) (hsmall : growthCost B.C μ T * k θ ≤ 1/4)
    (hu : update U W hμ B S I = U) :
    ‖U‖ ≤ Real.exp (|θ| * T/2) * Real.sqrt (4 * ‖reweight θ I‖^2 + 4) := by
  have hb : ‖reweight θ U - reweight θ I‖ ≤
      Real.sqrt ((1/4) * (4 + ‖reweight θ U‖^2)) := by
    change ‖(reweight θ U).val - (reweight θ I).val‖ ≤ _
    apply lp.norm_le_of_forall_le (Real.sqrt_nonneg _)
    intro q
    change ‖(reweight θ U).val q - (reweight θ I).val q‖ ≤ _
    conv_lhs => rw [← hu]
    rw [reweight_apply,reweight_apply,← smul_sub,update_apply,
      add_sub_cancel_left,smul_smul,← weight_ratio,norm_smul,
      Real.norm_eq_abs,abs_of_pos (weight_pos _ _ _)]
    exact Real.le_sqrt_of_sq_le ((weighted_image B S W U hC hθ hμ q).trans
      (mul_le_mul_of_nonneg_right hsmall (by positivity)))
  have hl := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [Real.sq_sqrt (by positivity)] at hl
  have hn : ‖reweight θ U‖ ≤ Real.sqrt (4 * ‖reweight θ I‖^2 + 4) := by
    apply Real.le_sqrt_of_sq_le
    have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add (reweight θ U)
      (reweight θ I)) 2
    nlinarith only [hl,hh,sq_nonneg (‖reweight θ U - reweight θ I‖ - ‖reweight θ I‖)]
  have he := norm_reweight_le 0 (reweight θ U)
  rw [reweight_roundtrip,sub_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le)

/-- For a fixed set of horizon bounds the uniform estimate uses the growth
constant, never the n-dependent Lipschitz bound of the approximations. -/
theorem uniform_regularized {b σ : Coefficient} {γ : ℝ} {C L K a d : ℝ≥0}
    (h : HorizonBounds b σ γ T C L K a d) (hb : Measurable b) (hσ : Measurable σ)
    (φ : StateMollifier) (f : CTem) (α : PositiveExponent) :
    ∃ M : ℝ, ∀ n : ℕ, ∀ hn : 0 < n, ∃ U : space P F 2 T 0 α.val,
      Mild (drift h hb) (diffusion h hσ φ hn) W α f U ∧ ‖U‖ ≤ M := by
  obtain ⟨I,hi⟩ := initial_class P F f T α 2
  have hk : Tendsto (fun θ => growthCost C α.val T * k θ) atTop (𝓝 0) := by
    simpa only [mul_zero] using k_tendsto.const_mul (growthCost C α.val T)
  obtain ⟨θ,hθ,hs⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hk.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)))).exists
  refine ⟨Real.exp (|θ| * T/2) * Real.sqrt (4 * ‖reweight θ I‖^2 + 4),fun n hn => ?_⟩
  let B := drift h hb
  let S := diffusion h hσ φ hn
  obtain ⟨V,hv,_⟩ := unique_fixed_horizon B S W α I
  exact ⟨V,(mild_iff_fixed B S W α f I V hi).mpr hv,
    fixed_uniform B S W V I rfl hθ α.property.le hs hv⟩

end SheTheorem.Picard
