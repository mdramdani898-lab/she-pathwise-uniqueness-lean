module
public import SheTheorem.Linear.ItoPaths
public import SheTheorem.WeightedHeatL2

@[expose] public section
open MeasureTheory Set Filter Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear.Ito
open WeightedConvolution Point

variable {a δ : ℝ} {g d e : ℝ → ℝ}

theorem weightD_int (ha : 0 ≤ a) (hg : Integrable g (spatialMeasure a)) :
    Integrable (weightD a * g) := by
  apply ((spatial_integrable_iff.mp hg).norm.const_mul a).mono'
    ((continuous_weightD a).aestronglyMeasurable.mul (hg.aestronglyMeasurable.mono_ac (volume_ac a)))
  filter_upwards with x
  simp only [Pi.mul_apply,norm_mul,weightD,norm_neg,Real.norm_of_nonneg ha]
  have hh : ‖x / smoothRadius x‖ ≤ 1 := abs_radiusRatio_le _
  calc
    _ ≤ ‖stabilityWeight a x‖ * (a * 1) * ‖g x‖ := by gcongr
    _ = _ := by ring

theorem weightDD_int (ha : 0 ≤ a) (hg : Integrable g (spatialMeasure a)) :
    Integrable (weightDD a * g) := by
  apply ((spatial_integrable_iff.mp hg).norm.const_mul (a^2+a)).mono'
    ((continuous_weightDD a).aestronglyMeasurable.mul (hg.aestronglyMeasurable.mono_ac (volume_ac a)))
  filter_upwards with x
  have hb : ‖a^2 * (x / smoothRadius x)^2 - a / smoothRadius x^3‖ ≤ a^2 + a := by
    refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
    · rw [norm_mul,norm_pow,norm_pow,Real.norm_of_nonneg ha]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (show ‖x / smoothRadius x‖ ≤ 1 by rw [Real.norm_eq_abs]; exact abs_radiusRatio_le x))
    rw [Real.norm_of_nonneg (div_nonneg ha (pow_nonneg (smoothRadius_pos x).le _))]
    exact div_le_self ha (one_le_pow₀ (smoothRadius_ge x))
  simp only [Pi.mul_apply,weightDD]
  rw [norm_mul,norm_mul,norm_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
    (norm_nonneg _)).trans_eq (by ring)

theorem ψ_pos (x : ℝ) : 0 ≤ ψ x := div_nonneg (pow_nonneg (nn x) _) (sq_nonneg _)

theorem ibp (ha : 0 < a)
    (hg : ∀ x, HasDerivAt g (d x) x) (hd : ∀ x, HasDerivAt d (e x) x)
    (ig : MemLp g 2 (spatialMeasure a)) (id' : MemLp d 2 (spatialMeasure a))
    (ie : MemLp e 2 (spatialMeasure a)) :
    (∫ x, ψ₁ (g x) * e x ∂spatialMeasure a) ≤
      a^2 * ∫ x, ψ (g x) ∂spatialMeasure a := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial ha
  let u (x) := ψ (g x)
  let v (x) := ψ₁ (g x) * d x
  let b (x) := ψ₁ (g x) * e x
  let c (x) := ψ₂ (g x) * d x ^ 2
  have hu (x) : HasDerivAt u (v x) x := (dψ (g x)).comp x (hg x)
  have hv (x) : HasDerivAt v ((c+b) x) x := by
    refine (((dψ₁ (g x)).comp x (hg x)).mul (hd x)).congr_deriv ?_
    simp only [c,b,Pi.add_apply,Function.comp_apply]
    ring
  have iu : Integrable u (spatialMeasure a) := by
    refine (ig.integrable (by norm_num)).norm.mono'
      (cont₀.comp_aestronglyMeasurable ig.aestronglyMeasurable) ?_
    filter_upwards with x
    simpa only [Real.norm_eq_abs,show ψ 0 = 0 by norm_num [ψ,neg],sub_zero] using lip (g x) 0
  have iv : Integrable v (spatialMeasure a) := (id'.integrable (by norm_num)).bdd_mul
    (cont₁.comp_aestronglyMeasurable ig.aestronglyMeasurable) (Eventually.of_forall fun _ => abs₁ _)
  have ib : Integrable b (spatialMeasure a) := (ie.integrable (by norm_num)).bdd_mul
    (cont₁.comp_aestronglyMeasurable ig.aestronglyMeasurable) (Eventually.of_forall fun _ => abs₁ _)
  have ic : Integrable c (spatialMeasure a) :=
    ((memLp_two_iff_integrable_sq id'.aestronglyMeasurable).mp id').bdd_mul
      (cont₂.comp_aestronglyMeasurable ig.aestronglyMeasurable)
      (Eventually.of_forall fun x => (Real.norm_of_nonneg (bounds (g x)).2.1).le.trans (bounds _).2.2)
  have h₁ := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := stabilityWeight a) (u' := weightD a) (v := v) (v' := c+b)
    (fun x _ => hasDerivAt_stabilityWeight a x) (fun x _ => hv x)
    (spatial_integrable_iff.mp (ic.add ib)) (weightD_int ha.le iv) (spatial_integrable_iff.mp iv)
  have h₂ := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := weightD a) (u' := weightDD a) (v := u) (v' := v)
    (fun x _ => hasDerivAt_weightD a x) (fun x _ => hu x)
    (weightD_int ha.le iv) (weightDD_int ha.le iu) (weightD_int ha.le iu)
  rw [h₂,neg_neg,← spatial_integral] at h₁
  change (∫ x, b x ∂spatialMeasure a) ≤ a^2 * ∫ x, u x ∂spatialMeasure a
  calc
    _ ≤ ∫ x, (c+b) x ∂spatialMeasure a :=
      integral_mono ib (ic.add ib) (fun x => le_add_of_nonneg_left
        (mul_nonneg (bounds (g x)).2.1 (sq_nonneg (d x))))
    _ = _ := h₁
    _ ≤ _ := by
      rw [spatial_integral,← integral_const_mul]
      apply integral_mono (weightDD_int ha.le iu) ((spatial_integrable_iff.mp iu).const_mul _)
      intro x
      exact (mul_le_mul_of_nonneg_right (weightDD_upper ha.le x) (ψ_pos (g x))).trans_eq (mul_assoc ..)

end SheTheorem.Linear.Ito
