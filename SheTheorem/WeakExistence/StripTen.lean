module
public import SheTheorem.WeakExistence.IncrementEnergy

@[expose] public section
open MeasureTheory Set Real Filter SheTheorem.Moments
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard
variable {T : ℝ≥0} {p q : Site T} {μ ρ D j : ℝ}

def modulus (q p : Site T) :=
  |q.2-p.2| ^ (1/2:ℝ) + |(q.1.val:ℝ)-p.1.val| ^ (1/4:ℝ)

theorem modulus_sq (q p : Site T) :
    |q.2-p.2| + √|(q.1.val:ℝ)-p.1.val| ≤ modulus q p ^ 2 := by
  have he (x : ℝ) (hx : 0 ≤ x) : x ^ (1/4:ℝ) = √(√x) := by
    rw [sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul hx]; norm_num
  rw [modulus,he _ (abs_nonneg _),← sqrt_eq_rpow,add_sq,sq_sqrt (abs_nonneg _),
    sq_sqrt (sqrt_nonneg _)]
  linarith [mul_nonneg (sqrt_nonneg |q.2-p.2|) (sqrt_nonneg √|(q.1.val:ℝ)-p.1.val|)]

theorem strip_abs {x : ℝ} (h : x ∈ Icc j (j+1)) : |x| ≤ |j|+1 := by
  rw [abs_le]
  constructor <;> linarith [h.1,h.2,le_abs_self j,neg_le_abs j]

theorem strip_gap (hμ : 0 ≤ μ) (hp : p.2 ∈ Icc j (j+1)) (hq : q.2 ∈ Icc j (j+1)) :
    (∫ z, gap μ q p z) ≤ gapCost μ 1 T * exp (μ * |j|)^2 * modulus q p ^ 2 := by
  have e : gapCost μ (|j|+1) T = gapCost μ 1 T * exp (μ*|j|)^2 := by
    unfold gapCost tiltCost
    rw [sq (exp _),← exp_add, mul_assoc _ (_ / _),div_mul_eq_mul_div,← exp_add]
    ring_nf
  refine (gap_estimate hμ (strip_abs hp) (strip_abs hq)).trans ?_
  rw [e]
  exact mul_le_mul_of_nonneg_left (modulus_sq ..)
    (mul_nonneg (gapCost_pos ..).le (sq_nonneg _))

def noiseCost (μ : ℝ) (T : ℝ≥0) := √(walshCost * gapCost μ 1 T)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    (A : Source T) (U : space P F 2 T 0 ρ) (W : WhiteNoise P F) (hρ : 0 ≤ ρ)

theorem Source.noise_strip (hb : TenBound P T 0 μ D (A.field U))
    (hμ : 0 ≤ μ) (hp : p.2 ∈ Icc j (j+1)) (hq : q.2 ∈ Icc j (j+1)) :
    let Y ω := A.Y U W hρ q ω - A.Y U W hρ p ω
    MemLp Y 10 P ∧ lpNorm Y 10 P ≤ noiseCost μ T * D * exp (μ * |j|) * modulus q p := by
  obtain ⟨hi,he⟩ := A.ten_difference U W hρ hb q p
  refine ⟨hi,?_⟩
  have hD := (mul_nonneg (weight_pos ..).le lpNorm_nonneg).trans (hb q).2
  apply le_of_sq_le_sq _ (by unfold noiseCost modulus; positivity)
  refine he.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (strip_gap hμ hp hq) (sq_nonneg D)) walshCost_pos.le).trans_eq ?_)
  unfold noiseCost
  rw [mul_pow (_ * exp _),mul_pow (_ * D),mul_pow (√_),sq_sqrt
    (mul_nonneg walshCost_pos.le (gapCost_pos ..).le)]
  ring

/-- One fixed construction exponent ρ, all positive moment weights β.
In particular no solution selection depends on the weight used for tightness. -/
theorem regularized_family_ten {b σ : Coefficient} {γ : ℝ} {C L K a d : ℝ≥0}
    (h : HorizonBounds b σ γ T C L K a d) (hb : Measurable b) (hσ : Measurable σ)
    (φ : StateMollifier) (f : CTem) (α : PositiveExponent) :
    ∃ V : ℕ → space P F 2 T 0 α.val,
      (∀ n : ℕ, ∀ hn : 0 < n, Mild (drift h hb) (diffusion h hσ φ hn) W α f (V n)) ∧
      ∀ β : PositiveExponent, ∃ M : ℝ, ∀ n : ℕ, 0 < n →
        TenBound P T 0 β.val M (rep (V n)) := by
  classical
  have he (n : ℕ) : ∃ X : space P F 2 T 0 α.val,
      ∀ hn : 0 < n, Mild (drift h hb) (diffusion h hσ φ hn) W α f X := by
    by_cases hn : 0 < n
    · obtain ⟨X,hX,_⟩ := existsUnique_mild_horizon (drift h hb) (diffusion h hσ φ hn) W α f
      exact ⟨X,fun _ => hX⟩
    exact ⟨0,fun hpos => (hn hpos).elim⟩
  choose V hv using he
  refine ⟨V,hv,fun β => ?_⟩
  obtain ⟨M,hm⟩ := uniform_ten W α β f T C
  exact ⟨M,fun n hn => hm _ _ rfl rfl _ (hv n hn)⟩

end SheTheorem.Picard
