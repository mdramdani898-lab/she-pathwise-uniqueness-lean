module
public import SheTheorem.WeakExistence.PicardLag

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {μ θ ψ : ℝ}

theorem weight_ratio (θ ψ μ : ℝ) (q : Site T) :
    weight ψ μ q = Real.exp ((θ-ψ)*q.1.val/2) * weight θ μ q := by
  unfold weight
  rw [← Real.exp_add]; congr 1; ring

theorem reweight_exists (ψ : ℝ) (U : space P F 2 T θ μ) :
    ∃ V : space P F 2 T ψ μ, ∀ q : Site T,
      V.val q = Real.exp ((θ-ψ)*q.1.val/2) • U.val q := by
  have hb (q : Site T) : weight ψ μ q * ‖(memLp_rep U q).toLp _‖ ≤
      Real.exp (|θ-ψ| * T/2) * ‖U‖ := by
    have he : U.val q = weight θ μ q • (memLp_rep U q).toLp _ := by
      apply Lp.ext
      filter_upwards [rep_ae U q,Lp.coeFn_smul (weight θ μ q) ((memLp_rep U q).toLp _),
        (memLp_rep U q).coeFn_toLp] with ω a b c
      simp only [a,b,c,Pi.smul_apply,smul_eq_mul]
    have hl := lp.norm_apply_le_norm ENNReal.top_ne_zero U.val q
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (weight_pos _ _ _)] at hl
    rw [weight_ratio θ, mul_assoc]
    apply mul_le_mul _ hl (mul_nonneg (weight_pos _ _ _).le (norm_nonneg _)) (by positivity)
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right
      (mul_le_mul (le_abs_self _) q.1.property q.1.val.property (abs_nonneg _)) (by norm_num)
  obtain ⟨V,hV⟩ := realize (fun q => (memLp_rep U q).toLp _) (predictable_rep U)
    (fun q => (memLp_rep U q).coeFn_toLp.symm) hb
  refine ⟨V,fun q => ?_⟩
  rw [hV,weight_ratio θ, mul_smul]
  apply congrArg (_ • ·)
  apply Lp.ext
  filter_upwards [rep_ae U q,Lp.coeFn_smul (weight θ μ q) ((memLp_rep U q).toLp _),
    (memLp_rep U q).coeFn_toLp] with ω a b c
  simp only [a,b,c,Pi.smul_apply,smul_eq_mul]

def reweight (ψ : ℝ) (U : space P F 2 T θ μ) := (reweight_exists ψ U).choose

theorem reweight_apply (ψ : ℝ) (U : space P F 2 T θ μ) (q : Site T) :
    (reweight ψ U).val q = Real.exp ((θ-ψ)*q.1.val/2) • U.val q :=
  (reweight_exists ψ U).choose_spec q

@[simp] theorem reweight_roundtrip (ψ : ℝ) (U : space P F 2 T θ μ) :
    reweight θ (reweight ψ U) = U := by
  apply Subtype.ext
  apply lp.ext
  funext q
  rw [reweight_apply,reweight_apply,smul_smul,← Real.exp_add,
    show (ψ-θ)*q.1.val/2+(θ-ψ)*q.1.val/2 = 0 by ring, Real.exp_zero, one_smul]

theorem reweight_sq (θ : ℝ) (U V : space P F 2 T 0 μ) (q : Site T) :
    weight θ μ q ^ 2 * (∫ ω, (rep U q.1 ω q.2 - rep V q.1 ω q.2)^2 ∂P) ≤
      ‖reweight θ U - reweight θ V‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm ENNReal.top_ne_zero
    ((reweight θ U).val - (reweight θ V).val) q) 2
  change ‖(reweight θ U).val q - (reweight θ V).val q‖ ^ 2 ≤ ‖reweight θ U - reweight θ V‖ ^ 2 at h
  rw [reweight_apply,reweight_apply,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),mul_pow,← pointwise_difference_sq] at h
  rw [weight_ratio 0,mul_pow,mul_assoc]
  exact h

theorem weighted_source (A : Source T) (U V : space P F 2 T 0 μ) (θ : ℝ) (q : Site T) :
    weight θ μ q ^ 2 * (∫ ω, (A.field U - A.field V) q.1 ω q.2 ^ 2 ∂P) ≤
      A.lip^2 * ‖reweight θ U - reweight θ V‖^2 := by
  have h := (memLp_rep U q).sub (memLp_rep V q)
  have hi : Integrable (fun ω => (rep U q.1 ω q.2 - rep V q.1 ω q.2)^2) P :=
    (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h
  have hb (ω : Ω) : (A.field U - A.field V) q.1 ω q.2 ^ 2 ≤
      A.lip^2 * (rep U q.1 ω q.2 - rep V q.1 ω q.2)^2 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (A.bound _ q.1.property q.2 _ _) 2).trans_eq
      (by rw [mul_pow, sq_abs])
  have hd := integral_mono (A.difference_envelope U V _ q.1.property q.2).1
    (hi.const_mul (A.lip^2)) hb
  refine (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans ?_
  rw [integral_const_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (reweight_sq θ U V q) (sq_nonneg _)

end SheTheorem.Picard
