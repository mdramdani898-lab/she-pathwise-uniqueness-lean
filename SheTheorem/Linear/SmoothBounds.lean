module
public import SheTheorem.Linear.SmoothSolution

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear.Smooth
open WeightedConvolution

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a υ : ℝ}
  (W : WhiteNoise P F) (ε : ℝ≥0) (D : Data P F s t a)

/-- Equation (29) with the same lag and multiplier bound as for white noise. -/
theorem estimate (Y : Trial P F s t a) (hr : r ∈ Icc s t) :
    ENNReal.ofReal (‖noise W ε D.β Y D.positive hr‖^2) ≤
      ∫⁻ q in Ioo (s:ℝ) (r:ℝ), ENNReal.ofReal (lag a (r-q) *
        ((D.β.K:ℝ)^2 * ‖Y.state q.toNNReal‖^2)) :=
  (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
    (noise_le W ε D.β Y D.positive hr) 2)).trans (noise_bound W D.β Y D.positive hr)

theorem zero_eq (Y : Trial P F s t a) (hr : r ∈ Icc s t) :
    step W 0 D Y hr = Linear.step W D Y hr := by
  rw [step,Linear.step]
  congr 1
  have ht := (noise_limit W D.β Y D.positive hr)
  have he := eq_of_tendsto_nhds ht
  exact he

theorem original_solution (r : ℝ≥0) (hr : r ∈ Icc s t) :
    (solution W 0 D).state r = (Linear.solution W D).state r := by
  apply Linear.solution_unique W D _ r hr
  apply Linear.solves_iff.mpr
  intro q hq
  rw [← zero_eq,(solution_solves W 0 D q hq).2]

theorem discount_le (hυ : 0 ≤ υ) (h : s ≤ r) : discount υ s r ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg hυ (sub_nonneg.mpr (show (s:ℝ) ≤ r from h))))

/-- A single deterministic second moment bound, independent of ε and time. -/
theorem uniform :
    ∃ C : ℝ, ∀ ε : ℝ≥0, ∀ q ∈ Icc s t, ‖(solution W ε D).state q‖^2 ≤ C := by
  obtain ⟨B,hB⟩ := D.forcing_bound
  let υ := D.rate + 1
  have hυ : D.rate < υ := lt_add_one _
  have h0 := D.rate_nonneg.trans hυ.le
  refine ⟨4*B^2 / discount υ s t,fun δ q hq => ?_⟩
  let Y := solution W δ D
  have h : Y.size υ ≤ 2*B^2 + Y.size υ/2 := by
    refine csSup_le ⟨_,q,hq,rfl⟩ ?_
    rintro _ ⟨r,hr,rfl⟩
    have hn := noise_discounted W D.β Y D.positive hr hυ
      (Y.size_nonneg h0 (hr.1.trans hr.2)) (fun _ hx => Y.le_size h0 hx)
    have hm : ‖Y.state r‖ ≤ B + ‖Linear.noise W D.β Y D.positive hr‖ := by
      rw [show Y.state r = step W δ D Y hr from (solution_solves W δ D _ hr).2,step]
      exact (norm_add_le _ _).trans (add_le_add (hB _ hr.2) (noise_le W δ D.β Y D.positive hr))
    have hs : ‖Y.state r‖^2 ≤ 2*B^2 + 2*‖Linear.noise W D.β Y D.positive hr‖^2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans (by
        nlinarith [sq_nonneg (B-‖Linear.noise W D.β Y D.positive hr‖)])
    change discount υ s r * ‖Y.state r‖^2 ≤ _
    refine (mul_le_mul_of_nonneg_left hs (discount_pos _ _ _).le).trans ?_
    linarith [mul_le_of_le_one_left (sq_nonneg B) (discount_le h0 hr.1)]
  have hd : discount υ s t ≤ discount υ s q :=
    exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (show (q:ℝ) ≤ t from hq.2) _) h0))
  rw [le_div_iff₀ (discount_pos _ _ _),mul_comm]
  exact (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans
    ((Y.le_size h0 hq).trans (by linarith))

theorem error_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ≥0, ∀ q ∈ Icc s t,
    ‖(solution W ε D).state q - (Linear.solution W D).state q‖ ≤ B := by
  obtain ⟨C,h⟩ := uniform W D
  refine ⟨√C + √C,by positivity,fun δ q hq => ?_⟩
  rw [← original_solution W D q hq]
  exact (norm_sub_le _ _).trans (add_le_add (Real.le_sqrt_of_sq_le (h δ q hq))
    (Real.le_sqrt_of_sq_le (h 0 q hq)))

end SheTheorem.Linear.Smooth
