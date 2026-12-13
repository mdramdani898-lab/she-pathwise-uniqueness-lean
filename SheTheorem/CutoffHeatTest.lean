module
public import SheTheorem.BackwardHeatTest

@[expose] public section
open Topology Filter MeasureTheory Set Real
open scoped NNReal ContDiff
noncomputable section
namespace SheTheorem.SmoothTest

theorem hasDx (φ : SmoothTest) (x : ℝ) : HasDerivAt φ.val (φ.dx x) x :=
  ((contDiff_infty_iff_deriv.mp φ.smooth).1 x).hasDerivAt

def rescale (χ : SmoothTest) (R : PositiveExponent) : SmoothTest where
  val x := χ (R.val⁻¹ * x)
  smooth := χ.smooth.comp (contDiff_const.mul contDiff_id)
  compact := χ.compact.comp_smul (inv_ne_zero R.property.ne')

theorem rescale_dx (χ : SmoothTest) (R : PositiveExponent) (x : ℝ) :
    (χ.rescale R).dx x = χ.dx (R.val⁻¹*x) * R.val⁻¹ := by
  have h := (χ.hasDx (R.val⁻¹*x)).comp x ((hasDerivAt_id' x).const_mul R.val⁻¹)
  rw [mul_one] at h
  exact h.deriv

theorem rescale_dd (χ : SmoothTest) (R : PositiveExponent) (x : ℝ) :
    (χ.rescale R).dx.dx x = χ.dx.dx (R.val⁻¹*x) * (R.val⁻¹)^2 := by
  have h := ((χ.dx.hasDx (R.val⁻¹*x)).comp x
    ((hasDerivAt_id' x).const_mul R.val⁻¹)).mul_const R.val⁻¹
  rw [mul_one,mul_assoc,← sq] at h
  exact (h.congr_of_eventuallyEq (Eventually.of_forall (χ.rescale_dx R))).deriv

def truncated (φ χ : SmoothTest) (t : ℝ) : SmoothTest where
  val x := χ x * φ.flow t x
  smooth := χ.smooth.mul (φ.smooth_flow t)
  compact := χ.compact.mul_right (f' := φ.flow t)

theorem truncated_dx (φ χ : SmoothTest) (t x : ℝ) :
    (φ.truncated χ t).dx x = χ.dx x * φ.flow t x + χ x * φ.dx.flow t x :=
  ((χ.hasDx x).mul (φ.flow_dx t x)).deriv

theorem truncated_dd (φ χ : SmoothTest) (t x : ℝ) :
    (φ.truncated χ t).second x =
      χ.dx.dx x * φ.flow t x + 2 * χ.dx x * φ.dx.flow t x + χ x * φ.dx.dx.flow t x := by
  have h := ((χ.dx.hasDx x).mul (φ.flow_dx t x)).add ((χ.hasDx x).mul (φ.dx.flow_dx t x))
  change deriv (φ.truncated χ t).dx.val x = _
  rw [(h.congr_of_eventuallyEq (Eventually.of_forall (φ.truncated_dx χ t))).deriv]
  ring

/-- Compactly supported backward heat test. Its declared time derivative
extends to zero lag by the heat flow on the second derivative of φ. -/
def backward (φ χ : SmoothTest) (T : ℝ≥0) : MovingTest T where
  slice q := φ.truncated χ (T-q)
  dt q x := χ x * (-(1/2) * φ.dx.dx.flow (T-q) x)
  K := tsupport χ.val
  compact := χ.compact
  cont := (χ.smooth.continuous.comp continuous_snd).mul
    (φ.continuous_flow.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd))
  cont₂ := by
    simp_rw [truncated_dd]
    have hc (ψ : SmoothTest) : Continuous (fun p : ℝ × ℝ => ψ.flow (T-p.1) p.2) :=
      ψ.continuous_flow.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)
    exact (((χ.dx.dx.smooth.continuous.comp continuous_snd).mul (hc φ)).add
      ((continuous_const.mul (χ.dx.smooth.continuous.comp continuous_snd)).mul (hc φ.dx))).add
      ((χ.smooth.continuous.comp continuous_snd).mul (hc φ.dx.dx))
  cont_t := (χ.smooth.continuous.comp continuous_snd).mul
    (continuous_const.mul (φ.dx.dx.continuous_flow.comp
      ((continuous_const.sub continuous_fst).prodMk continuous_snd)))
  off := by
    intro q x hx
    have h₀ := image_eq_zero_of_notMem_tsupport hx
    have h₁ : χ.dx x = 0 := deriv_of_notMem_tsupport hx
    have h₂ : χ.dx.dx x = 0 := deriv_of_notMem_tsupport (fun h => hx (tsupport_deriv_subset h))
    rw [truncated_dd]
    simp [truncated,h₀,h₁,h₂]
  deriv := by
    intro x q hq
    have h := ((φ.flow_dt (sub_pos.mpr hq.2) x).comp q
      ((hasDerivAt_id' q).const_sub (T:ℝ))).const_mul (χ x)
    exact h.congr_deriv (by ring)

@[simp] theorem backward_terminal (φ χ : SmoothTest) (T : ℝ≥0) (x : ℝ) :
    (φ.backward χ T).slice T x = χ x * φ x := by simp [backward,truncated]

/-- Exact commutator of the backward heat equation with the spatial cutoff. -/
theorem backward_error (φ χ : SmoothTest) (R : PositiveExponent) (T : ℝ≥0) (q x : ℝ) :
    let η := φ.backward (χ.rescale R) T
    η.dt q x + (1/2) * (η.slice q).second x =
      R.val⁻¹ * χ.dx (R.val⁻¹*x) * φ.dx.flow (T-q) x +
        (1/2) * (R.val⁻¹)^2 * χ.dx.dx (R.val⁻¹*x) * φ.flow (T-q) x := by
  dsimp only [backward]
  rw [truncated_dd,rescale_dd,rescale_dx]
  ring

end SheTheorem.SmoothTest
