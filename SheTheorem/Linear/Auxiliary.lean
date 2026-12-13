module
public import SheTheorem.Linear.FixedPoint

@[expose] public section
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear.Stopped
open WeightedConvolution

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}
    {τ : Ω → WithTop ℝ≥0} {T s t r : ℝ≥0} {b σ : Coefficient} {κ : PositiveExponent} {n a : ℝ}
    (L R : Stopped W b σ τ T κ n) (ha : 0 < a) (hk : 2*κ.val < a)
    (hs : s ≤ T) (ht : t ≤ T) (h : PositiveExponent)

/-- The auxiliary process Z on one mesh interval with the signed clipped
ratio and the same white noise as the two stopped solutions. -/
def auxiliary : Trial P F s t a := solution W (L.comparison R ha hk hs ht h)

theorem auxiliary_solves :
    Solves W (L.comparison R ha hk hs ht h) (L.auxiliary R ha hk hs ht h) :=
  solution_solves _ _

theorem auxiliary_start (hst : s ≤ t) :
    (L.auxiliary R ha hk hs ht h).state s = L.X ha hk s - R.X ha hk s :=
  solution_initial W (L.comparison R ha hk hs ht h) hst

theorem auxiliary_unique {Y : Trial P F s t a}
    (hy : Solves W (L.comparison R ha hk hs ht h) Y) :
    ∀ r ∈ Icc s t, Y.state r = (L.auxiliary R ha hk hs ht h).state r :=
  solution_unique _ _ hy

/-- Equation (19), with a separate weighted Hilbert class at every time. -/
theorem auxiliary_bounded :
    ∃ C : ℝ, ∀ r ∈ Icc s t, ‖(L.auxiliary R ha hk hs ht h).state r‖^2 ≤ C :=
  (L.auxiliary R ha hk hs ht h).bounded

def discrepancy (r : ℝ≥0) : State P a :=
  L.X ha hk r - R.X ha hk r - (L.auxiliary R ha hk hs ht h).state r

theorem discrepancy_start (hst : s ≤ t) : L.discrepancy R ha hk hs ht h s = 0 := by
  rw [discrepancy,L.auxiliary_start R ha hk hs ht h hst,sub_self]

/-- Equation (21) at every fixed r. The right side is the existing
weighted Walsh integral of β⁽ʰ⁾ X + Rʰ, with its domain proved from the data. -/
theorem discrepancy_eq (hr : r ∈ Icc s t) :
    L.discrepancy R ha hk hs ht h r =
      convolution W (L.pred_errorInput R h (L.auxiliary R ha hk hs ht h)) ha.le
        (L.error_finite R ha hk ht h (L.auxiliary R ha hk hs ht h) hr) :=
  L.error_convolution R ha hk hs ht h (L.auxiliary_solves R ha hk hs ht h) hr

theorem discrepancy_bound (hr : r ∈ Icc s t) :
    ENNReal.ofReal (‖L.discrepancy R ha hk hs ht h r‖^2) ≤
      cost P (L.errorInput R h (L.auxiliary R ha hk hs ht h)) s r a a ∧
    cost P (L.errorInput R h (L.auxiliary R ha hk hs ht h)) s r a a < ∞ :=
  ⟨L.error_bound R ha hk hs ht h (L.auxiliary_solves R ha hk hs ht h) hr,
    lt_top_iff_ne_top.mpr (cost_finite (L.error_finite R ha hk ht h _ hr))⟩

end SheTheorem.Linear.Stopped
