module

/- Adapted from SBM/Statement.lean (heatKernel), SBM/HeatKernel.lean (9–31)
and SBM/HeatKernelEstimates.lean (11–115) at
https://github.com/zhenyao-sun/SBM-Nonuniqueness-Lean/tree/6ba7a902bfa220028bbb2840abdd04bd0e100e81

MIT License

Copyright (c) 2026 Zhenyao_Sun

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace SheTheorem

/-- Free heat kernel for half the Laplacian. Only positive lags have unit mass. -/
noncomputable def heatKernel (t x : ℝ) : ℝ :=
  if 0 < t then (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(x ^ 2) / (2 * t)) else 0

theorem heatKernel_pos {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 < heatKernel t x := by
  rw [heatKernel, ite_eq_left ht]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)

theorem heatKernel_sub_eq_gaussianPDFReal {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    heatKernel t (x - y) = gaussianPDFReal x ⟨t, ht.le⟩ y := by
  erw [heatKernel, ite_eq_left ht, gaussianPDFReal_def, sub_sq_comm x y]
  rfl

theorem integrable_heatKernel_sub {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y => heatKernel t (x - y)) := by
  simpa only [heatKernel_sub_eq_gaussianPDFReal ht] using
    integrable_gaussianPDFReal x ⟨t, ht.le⟩

theorem integral_heatKernel_sub {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ y, heatKernel t (x - y)) = 1 := by
  have hvar : (⟨t, ht.le⟩ : ℝ≥0) ≠ 0 := by
    intro heq
    exact ht.ne' (congrArg (fun v : ℝ≥0 => (v : ℝ)) heq)
  simpa only [heatKernel_sub_eq_gaussianPDFReal ht] using
    integral_gaussianPDFReal_eq_one x hvar

theorem heatKernel_neg (t x : ℝ) : heatKernel t (-x) = heatKernel t x := by
  simp [heatKernel]

theorem heatKernel_nonneg (t x : ℝ) : 0 ≤ heatKernel t x := by
  by_cases ht : 0 < t
  · exact (heatKernel_pos ht x).le
  · simp [heatKernel, ht]

theorem heatKernel_le_at_zero {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatKernel t x ≤ heatKernel t 0 := by
  rw [heatKernel, ite_eq_left ht, heatKernel, ite_eq_left ht]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
  simp only [zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity)

theorem continuous_heatKernel {t : ℝ} (ht : 0 < t) : Continuous (heatKernel t) := by
  have hk : heatKernel t = fun x =>
      (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(x ^ 2) / (2 * t)) :=
    funext fun x => by rw [heatKernel, ite_eq_left ht]
  rw [hk]
  fun_prop

private theorem heatKernel_mul_completeSquare {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y z : ℝ) :
    heatKernel s (x - y) * heatKernel t (y - z) =
      heatKernel (s + t) (x - z) *
        heatKernel (s * t / (s + t)) ((t * x + s * z) / (s + t) - y) := by
  have hst : 0 < s + t := add_pos hs ht
  have hv : 0 < s * t / (s + t) := by positivity
  have hnorm : Real.sqrt (2 * Real.pi * s) * Real.sqrt (2 * Real.pi * t) =
      Real.sqrt (2 * Real.pi * (s + t)) * Real.sqrt (2 * Real.pi * (s * t / (s + t))) := by
    rw [← Real.sqrt_mul (show 0 ≤ 2 * Real.pi * s by positivity),
      ← Real.sqrt_mul (show 0 ≤ 2 * Real.pi * (s + t) by positivity)]
    congr 1
    field_simp [hst.ne']
  have hexp : -(x - y) ^ 2 / (2 * s) + -(y - z) ^ 2 / (2 * t) =
      -(x - z) ^ 2 / (2 * (s + t)) +
        -((t * x + s * z) / (s + t) - y) ^ 2 / (2 * (s * t / (s + t))) := by
    field_simp [hs.ne', ht.ne', hst.ne']
    ring
  simp only [heatKernel, ite_eq_left hs, ite_eq_left ht, ite_eq_left hst, ite_eq_left hv]
  calc
    _ = (Real.sqrt (2 * Real.pi * s) * Real.sqrt (2 * Real.pi * t))⁻¹ *
        Real.exp (-(x - y) ^ 2 / (2 * s) + -(y - z) ^ 2 / (2 * t)) := by
          rw [Real.exp_add, mul_inv_rev]
          ring
    _ = _ := by
      rw [hnorm, hexp, Real.exp_add, mul_inv_rev]
      ring

theorem integrable_heatKernel_mul_heatKernel {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x z : ℝ) : Integrable (fun y => heatKernel s (x - y) * heatKernel t (y - z)) := by
  simp_rw [heatKernel_mul_completeSquare hs ht x _ z]
  exact (integrable_heatKernel_sub (show 0 < s * t / (s + t) by positivity) _).const_mul _

/-- The free heat kernel composes at positive lags by Gaussian convolution. -/
theorem integral_heatKernel_mul_heatKernel {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x z : ℝ) :
    (∫ y, heatKernel s (x - y) * heatKernel t (y - z)) = heatKernel (s + t) (x - z) := by
  simp_rw [heatKernel_mul_completeSquare hs ht x _ z]
  rw [integral_const_mul, integral_heatKernel_sub (show 0 < s * t / (s + t) by positivity),
    mul_one]

/-- Squaring the kernel gives an explicit mass at twice the lag. -/
theorem integral_sq_heatKernel_sub {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ y, heatKernel t (x - y) ^ 2) = heatKernel (2 * t) 0 := by
  calc
    _ = ∫ y, heatKernel t (x - y) * heatKernel t (y - x) := by
      apply integral_congr_ae
      refine ae_of_all _ fun y => ?_
      dsimp only
      rw [show y - x = -(x - y) by ring, heatKernel_neg, pow_two]
    _ = _ := by
      rw [integral_heatKernel_mul_heatKernel ht ht, sub_self, two_mul]

/-- The squared distance between two kernels gives the `L²` time-continuity
estimate used in the positive-time weak-to-mild argument. -/
theorem integral_sq_sub_heatKernel_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    (∫ y, (heatKernel s (x - y) - heatKernel t (x - y)) ^ 2) =
      heatKernel (2 * s) 0 - 2 * heatKernel (s + t) 0 + heatKernel (2 * t) 0 := by
  have hsym (y : ℝ) (r : ℝ) : heatKernel r (y - x) = heatKernel r (x - y) := by
    rw [show y - x = -(x - y) by ring, heatKernel_neg]
  have hi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      Integrable (fun y => heatKernel a (x - y) * heatKernel b (x - y)) := by
    simpa only [hsym] using integrable_heatKernel_mul_heatKernel ha hb x x
  have hss : Integrable (fun y => heatKernel s (x - y) ^ 2) := by
    simpa only [pow_two] using hi hs hs
  have htt : Integrable (fun y => heatKernel t (x - y) ^ 2) := by
    simpa only [pow_two] using hi ht ht
  have hst := (hi hs ht).const_mul 2
  have hcross :
      (∫ y, heatKernel s (x - y) * heatKernel t (x - y)) = heatKernel (s + t) 0 := by
    simpa only [hsym, sub_self] using integral_heatKernel_mul_heatKernel hs ht x x
  calc
    _ = ∫ y, (heatKernel s (x - y) ^ 2 -
        2 * (heatKernel s (x - y) * heatKernel t (x - y))) + heatKernel t (x - y) ^ 2 := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by ring
    _ = _ := by
      rw [show (∫ y, (heatKernel s (x - y) ^ 2 -
            2 * (heatKernel s (x - y) * heatKernel t (x - y))) + heatKernel t (x - y) ^ 2) =
          (∫ y, heatKernel s (x - y) ^ 2 - 2 * (heatKernel s (x - y) * heatKernel t (x - y))) +
            (∫ y, heatKernel t (x - y) ^ 2) from
          integral_add (hss.sub hst) htt]
      rw [integral_sub hss hst, integral_const_mul, integral_sq_heatKernel_sub hs,
        integral_sq_heatKernel_sub ht, hcross]

/-- Covariance integral with both kernels written in the noise coordinate y. -/
theorem heatKernel_cross {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x z : ℝ) :
    Integrable (fun y => heatKernel s (x - y) * heatKernel t (z - y)) ∧
    (∫ y, heatKernel s (x - y) * heatKernel t (z - y)) = heatKernel (s + t) (x - z) := by
  have he (y : ℝ) : heatKernel t (y - z) = heatKernel t (z - y) := by
    rw [← neg_sub z y,heatKernel_neg]
  simpa only [he] using And.intro (integrable_heatKernel_mul_heatKernel hs ht x z)
    (integral_heatKernel_mul_heatKernel hs ht x z)

theorem memLp_two_heatKernel_sub {t : ℝ} (ht : 0 < t) (x : ℝ) :
    MemLp (fun y => heatKernel t (x - y)) 2 volume := by
  apply (memLp_two_iff_integrable_sq (integrable_heatKernel_sub ht x).aestronglyMeasurable).mpr
  simpa only [sq] using (heatKernel_cross ht ht x x).1

end SheTheorem
