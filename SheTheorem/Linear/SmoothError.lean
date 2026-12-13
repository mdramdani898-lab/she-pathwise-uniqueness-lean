module
public import SheTheorem.Linear.SmoothBounds

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear.Smooth
open WeightedConvolution

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a υ : ℝ}
  (W : WhiteNoise P F) (ε : ℝ≥0) (D : Data P F s t a)

def gap := (solution W ε D).diff (Linear.solution W D)

def density (υ : ℝ) (r : ℝ≥0) (q : ℝ) :=
  ENNReal.ofReal (discount υ s r * lag a (r-q) * (D.β.K:ℝ)^2) *
    moment P (gap W ε D).field a q

theorem measurable_density (υ : ℝ) (r : ℝ≥0) : Measurable (density W ε D υ r) := by
  have hm : Measurable (fun z : (ℝ × Ω) × ℝ =>
      ENNReal.ofReal (stabilityWeight a z.2) *
      ENNReal.ofReal ((gap W ε D).field z.1.1.toNNReal z.1.2 z.2 ^ 2)) :=
    ((continuous_stabilityWeight a).measurable.comp measurable_snd).ennreal_ofReal.mul
      (((measurable_B (gap W ε D).pred).comp
        ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)).pow_const 2).ennreal_ofReal
  unfold density
  refine Measurable.mul ?_ (hm.lintegral_prod_right'.lintegral_prod_right')
  unfold lag
  fun_prop

def kernel (D : Data P F s t a) (υ : ℝ) (r : ℝ≥0) (q : ℝ) :=
  ENNReal.ofReal ((D.β.K:ℝ)^2 * singular (υ-a^2/4) (r-q))

omit [IsProbabilityMeasure P] in
theorem mass (hυ : D.rate < υ) (hr : s ≤ r) :
    (∫⁻ q in Ioo (s:ℝ) (r:ℝ), kernel D υ r q) ≤ ENNReal.ofReal (1/4) := by
  unfold Data.rate at hυ
  have hd : 0 < υ-a^2/4 := by nlinarith [sq_nonneg ((D.β.K:ℝ)^2)]
  simp only [kernel,ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (singular_interval hd (show (s:ℝ) ≤ r from hr)) _).trans ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (quarter hυ)

theorem density_eq (υ : ℝ) (hr : r ≤ t) {q : ℝ} (hq : q ∈ Ioo (s:ℝ) (r:ℝ)) :
    density W ε D υ r q = kernel D υ r q * ENNReal.ofReal
      (discount υ s q.toNNReal * ‖(gap W ε D).state q.toNNReal‖^2) := by
  rw [density,kernel,(gap W ε D).moment_eq D.positive (of_lag hr hq),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (discount_pos _ _ _).le
      (lag_nonneg _ _)) (sq_nonneg _)),
    ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (show 0 ≤ singular _ _ by
      unfold singular; positivity)),discount_kernel _ _ _ (s.property.trans hq.1.le)]
  congr 1
  ring

def residue (hr : r ∈ Icc s t) :=
  ‖noise W ε D.β (Linear.solution W D) D.positive hr -
    Linear.noise W D.β (Linear.solution W D) D.positive hr‖

theorem residue_limit (hr : r ∈ Icc s t) :
    Tendsto (fun δ => residue W δ D hr) (𝓝 0) (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp (noise_limit W D.β (Linear.solution W D) D.positive hr)

theorem recursion (υ : ℝ) (hr : r ∈ Icc s t) {B : ℝ}
    (hb : ‖(gap W ε D).state r‖ ≤ B) :
    ENNReal.ofReal (discount υ s r * ‖(gap W ε D).state r‖^2) ≤
      (∫⁻ q in Ioo (s:ℝ) (r:ℝ), density W ε D υ r q) +
        ENNReal.ofReal (discount υ s r * (2 * B * residue W ε D hr)) := by
  let V := Linear.noise W D.β (gap W ε D) D.positive hr
  have hn : ‖(gap W ε D).state r‖ ≤ ‖V‖ + residue W ε D hr := by
    change ‖(solution W ε D).state r - (Linear.solution W D).state r‖ ≤ _
    rw [(solution_solves W ε D r hr).2,(Linear.solution_solves W D r hr).2]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (step W ε D (Linear.solution W D) hr) _).trans
      (add_le_add (step_sub_le W ε D _ _ hr) ?_)
    rw [step,Linear.step,add_sub_add_left_eq_sub]
    exact le_rfl
  have he : ‖(gap W ε D).state r‖^2 ≤ ‖V‖^2 + 2 * B * residue W ε D hr := by
    have h0 : 0 ≤ residue W ε D hr := norm_nonneg _
    nlinarith [sq_nonneg (‖(gap W ε D).state r‖ - ‖V‖),
      mul_le_mul_of_nonneg_left hn (norm_nonneg ((gap W ε D).state r)),
      mul_le_mul_of_nonneg_right hb h0]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he (discount_pos υ s r).le)).trans ?_
  rw [mul_add]
  refine ENNReal.ofReal_add_le.trans (add_le_add_left ?_ _)
  rw [ENNReal.ofReal_mul (discount_pos _ _ _).le]
  refine (mul_le_mul_right (noise_bound W D.β (gap W ε D) D.positive hr) _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
  rw [density,(gap W ε D).moment_eq D.positive (of_lag hr.2 hq),
    ← ENNReal.ofReal_mul (discount_pos _ _ _).le,
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (discount_pos _ _ _).le (lag_nonneg _ _)) (sq_nonneg _))]
  congr 1
  ring

end SheTheorem.Linear.Smooth
