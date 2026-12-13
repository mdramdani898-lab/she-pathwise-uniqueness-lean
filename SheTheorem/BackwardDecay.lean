module
public import SheTheorem.CutoffHeatTest

@[expose] public section
open Topology Filter MeasureTheory Set Real
open scoped NNReal
noncomputable section
namespace SheTheorem.SmoothTest

/-- Uniform in the weight exponent, to allow optimization for a Gaussian tail. -/
theorem flow_envelope (φ : SmoothTest) :
    ∃ M R : ℝ, 0 ≤ M ∧ 0 ≤ R ∧ ∀ a t x : ℝ, 0 ≤ a → 0 ≤ t →
      ‖φ.flow t x‖ ≤ M * exp (a*R + a^2*t/2 - a*|x|) := by
  obtain ⟨M,hM⟩ := φ.compact.exists_bound_of_continuous φ.smooth.continuous
  obtain ⟨R,hR⟩ := φ.compact.isCompact.exists_bound_of_continuousOn
    (f := fun x : ℝ => √(1+x^2)) (by fun_prop)
  have hm := (norm_nonneg _).trans (hM 0)
  refine ⟨M,|R|,hm,abs_nonneg _,?_⟩
  intro a t x ha ht
  let C := M * exp (a*|R|)
  have hc : 0 ≤ C := by unfold C; positivity
  have hφ (y : ℝ) : ‖φ y‖ ≤ C * stabilityWeight a y := by
    by_cases hy : y ∈ tsupport φ.val
    · rw [show C = M * exp (a*|R|) from rfl,stabilityWeight,mul_assoc,← exp_add]
      apply (hM y).trans
      apply le_mul_of_one_le_right hm
      apply one_le_exp_iff.mpr
      rw [neg_mul,← sub_eq_add_neg,← mul_sub]
      exact mul_nonneg ha (sub_nonneg.mpr ((le_abs_self _).trans
        ((hR y hy).trans (le_abs_self R))))
    rw [image_eq_zero_of_notMem_tsupport hy,norm_zero]
    exact mul_nonneg hc (stabilityWeight_pos _ _).le
  have hw : Integrable (fun z => heatKernel 1 z * stabilityWeight a (x - √t*z)) := by
    refine (heatKernel_integrable zero_lt_one).norm.mono'
      (((continuous_heatKernel zero_lt_one).mul ((continuous_stabilityWeight a).comp
        (continuous_const.sub (continuous_const.mul continuous_id')))).aestronglyMeasurable) ?_
    filter_upwards [] with z
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_stabilityWeight_le ha _)
  have hI : Integrable (fun z => heatKernel 1 z * φ (x - √t*z)) := by
    refine ((heatKernel_integrable zero_lt_one).norm.mul_const M).mono'
      (((continuous_heatKernel zero_lt_one).mul (φ.smooth.continuous.comp
        (continuous_const.sub (continuous_const.mul continuous_id')))).aestronglyMeasurable) ?_
    filter_upwards [] with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  calc
    ‖φ.flow t x‖ ≤ C * heatAverage (stabilityWeight a) t x := by
      unfold flow heatAverage
      rw [← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (integral_mono hI.norm (hw.const_mul C) ?_)
      intro z
      dsimp only
      rw [norm_mul,Real.norm_of_nonneg (heatKernel_nonneg _ _),mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (hφ _) (heatKernel_nonneg _ _)
    _ ≤ C * (exp (a^2*t/2) * exp (-a * |x|)) :=
      mul_le_mul_of_nonneg_left ((heatAverage_stabilityWeight_le ha ht x).trans
        (mul_le_mul_of_nonneg_left (stabilityWeight_le ha x) (exp_pos _).le)) hc
    _ = _ := by unfold C; rw [mul_assoc,← exp_add,← exp_add]; congr 2; ring

/-- Uniform Gaussian domination up to and including zero lag. Apply also to
φ.dx and φ.dx.dx for the derivatives in the backward test. -/
theorem gaussian_tail (φ : SmoothTest) (T : ℝ≥0) :
    ∃ M c : ℝ, 0 ≤ M ∧ 0 < c ∧ ∀ t ∈ Icc 0 (T:ℝ), ∀ x, ‖φ.flow t x‖ ≤ M * exp (-c*x^2) := by
  obtain ⟨M,R,hm,_,h⟩ := φ.flow_envelope
  let L := (T:ℝ) + 1
  have hL : 0 < L := by unfold L; positivity
  refine ⟨M * exp (R^2/L),1/(4*L),by positivity,by positivity,?_⟩
  intro t ht x
  refine (h (|x|/L) t x (by positivity) ht.1).trans ?_
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hm
  apply exp_le_exp.mpr
  have htL : t ≤ L := ht.2.trans (le_add_of_nonneg_right zero_le_one)
  have hp := mul_le_mul_of_nonneg_left htL (sq_nonneg (|x|/L))
  calc
    _ ≤ (|x|/L)*R + (|x|/L)^2 * L/2 - (|x|/L)*|x| := by linarith
    _ ≤ _ := by
      field_simp
      nlinarith [sq_nonneg (|x|-2*R),sq_abs x]

theorem exponential_tail (φ : SmoothTest) (T : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 (T:ℝ), ∀ x, ‖φ.flow t x‖ ≤ M * exp (-a*|x|) := by
  obtain ⟨M,R,hm,_,h⟩ := φ.flow_envelope
  refine ⟨M*exp (a*R+a^2*T/2),by positivity,?_⟩
  intro t ht x
  refine (h a t x ha ht.1).trans ?_
  rw [mul_assoc,← exp_add,neg_mul,← sub_eq_add_neg]
  gcongr
  exact ht.2

end SheTheorem.SmoothTest
