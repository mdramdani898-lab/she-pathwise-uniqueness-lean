module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section

open scoped NNReal

namespace SheTheorem

/-- A coefficient on nonnegative time, the real line and the real state variable. -/
abbrev Coefficient := ℝ≥0 × ℝ × ℝ → ℝ

/-- Joint Borel regularity of the two coefficients in equation (1). -/
def BorelCoefficients (b σ : Coefficient) : Prop := Measurable b ∧ Measurable σ

/-- The three bounds of (H) with one choice of constants on a finite horizon. -/
structure HorizonBounds (b σ : Coefficient) (γ : ℝ) (T : ℝ≥0)
    (C L K a m : ℝ≥0) : Prop where
  growth : ∀ t ≤ T, ∀ x z, |b (t, x, z)| + |σ (t, x, z)| ≤ C * (1 + |z|)
  drift : ∀ t ≤ T, ∀ x z w, |b (t, x, z) - b (t, x, w)| ≤ L * |z - w|
  diffusion : ∀ t ≤ T, ∀ x z w, |z - w| ≤ 1 →
    |σ (t, x, z) - σ (t, x, w)| ≤
      K * Real.exp (a * |x|) * (1 + |z| + |w|) ^ (m : ℝ) * |z - w| ^ γ

/-- Bounds with a prescribed exponent, including the critical endpoint. -/
def ConditionHAt (b σ : Coefficient) (γ : ℝ) : Prop :=
  γ ∈ Set.Icc (3 / 4 : ℝ) 1 ∧
    ∀ T : ℝ≥0, ∃ C L K a m : ℝ≥0, HorizonBounds b σ γ T C L K a m

/-- The exponent is chosen before the horizon. -/
def ConditionH (b σ : Coefficient) : Prop := ∃ γ, ConditionHAt b σ γ

end SheTheorem
