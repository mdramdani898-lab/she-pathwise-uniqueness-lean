module
public import SheTheorem.Linear.Discount

@[expose] public section
open MeasureTheory Set Filter Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear
open WeightedConvolution
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a υ : ℝ}

/-- Square of the exponentially weighted uniform L² norm in Lemma 2.20. -/
def Trial.size (Y : Trial P F s t a) (υ : ℝ) :=
  sSup ((fun q => discount υ s q * ‖Y.state q‖^2) '' Icc s t)

theorem Trial.le_size (Y : Trial P F s t a) (hυ : 0 ≤ υ) (hr : r ∈ Icc s t) :
    discount υ s r * ‖Y.state r‖^2 ≤ Y.size υ := by
  obtain ⟨C,hC⟩ := Y.bounded
  refine le_csSup ⟨C,?_⟩ ⟨r,hr,rfl⟩
  rintro _ ⟨q,hq,rfl⟩
  refine (mul_le_of_le_one_left (sq_nonneg _) ?_).trans (hC q hq)
  exact exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg hυ (sub_nonneg.mpr (show (s:ℝ) ≤ q from hq.1))))

theorem Trial.size_nonneg (Y : Trial P F s t a) (hυ : 0 ≤ υ) (hs : s ≤ t) :
    0 ≤ Y.size υ :=
  (mul_nonneg (discount_pos _ _ _).le (sq_nonneg _)).trans (Y.le_size hυ ⟨le_rfl,hs⟩)

variable [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {D : Data P F s t a} {Y Z : Trial P F s t a}

theorem step_difference (W : WhiteNoise P F) (D : Data P F s t a) (Y Z : Trial P F s t a)
    (hυ : a^2/4 + 4*(D.β.K:ℝ)^4 < υ) (hr : r ∈ Icc s t) :
    discount υ s r * ‖step W D Y hr - step W D Z hr‖^2 ≤ (Y.diff Z).size υ / 4 := by
  have h0 := (show 0 ≤ a^2/4 + 4*(D.β.K:ℝ)^4 by positivity).trans hυ.le
  rw [step_sub]
  exact noise_discounted W D.β (Y.diff Z) D.positive hr hυ
    ((Y.diff Z).size_nonneg h0 (hr.1.trans hr.2)) (fun _ hq => (Y.diff Z).le_size h0 hq)

/-- No dependence on the chosen representative, even at individual times. -/
theorem step_congr (W : WhiteNoise P F) (D : Data P F s t a)
    (he : ∀ q ∈ Icc s t, Y.state q = Z.state q) (hr : r ∈ Icc s t) :
    step W D Y hr = step W D Z hr := by
  let υ := a^2/4 + 4*(D.β.K:ℝ)^4 + 1
  have h := noise_discounted W D.β (Y.diff Z) D.positive hr (υ := υ) (lt_add_one _)
    (le_refl 0) (by intro q hq; simp [Trial.diff,he q hq])
  rw [zero_div] at h
  rw [← sub_eq_zero,step_sub]
  exact norm_eq_zero.mp (by
    have hz := nonpos_of_mul_nonpos_right h (discount_pos _ _ _)
    nlinarith [norm_nonneg (noise W D.β (Y.diff Z) D.positive hr)])

/-- Uniqueness for equation (4) in the manuscript's fixed-time sense.
No positivity of the input, multiplier or solution is used. -/
theorem Solves.unique (hy : Solves W D Y) (hz : Solves W D Z) :
    ∀ q ∈ Icc s t, Y.state q = Z.state q := by
  intro q hq
  let υ := a^2/4 + 4*(D.β.K:ℝ)^4 + 1
  have hυ : a^2/4 + 4*(D.β.K:ℝ)^4 < υ := lt_add_one _
  have h0 : 0 ≤ υ := by unfold υ; positivity
  let U := Y.diff Z
  have h : U.size υ ≤ U.size υ / 4 := by
    refine csSup_le ⟨_,q,hq,rfl⟩ ?_
    rintro _ ⟨r,hr,rfl⟩
    change discount υ s r * ‖Y.state r - Z.state r‖^2 ≤ _
    rw [(hy r hr).2,(hz r hr).2]
    exact step_difference W D Y Z hυ hr
  have hm : discount υ s q * ‖Y.state q - Z.state q‖^2 ≤ 0 :=
    (U.le_size h0 hq).trans (by linarith)
  have hn := nonpos_of_mul_nonpos_right hm (discount_pos _ _ _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (Y.state q - Z.state q)]))

end SheTheorem.Linear
