module

/- Adapted from SBM/RegularizedConvolution.lean (convolutionKernel),
SBM/ConvolutionEnergy.lean and SBM/ConvolutionIncrements.lean at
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

public import SheTheorem.HeatKernel
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace SheTheorem

/-- Time and space, extended by zero at nonpositive times and at the singular endpoint. -/
def convolutionKernel (t x : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 ∧ p.1 < t then heatKernel (t - p.1) (x - p.2) else 0

theorem measurable_convolutionKernel (t x : ℝ) : Measurable (convolutionKernel t x) := by
  have htime : Measurable fun p : ℝ × ℝ => t - p.1 := measurable_const.sub measurable_fst
  have hspace : Measurable fun p : ℝ × ℝ => x - p.2 := measurable_const.sub measurable_snd
  unfold convolutionKernel heatKernel
  refine Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_const)) ?_ measurable_const
  refine Measurable.ite (measurableSet_lt measurable_const htime) ?_ measurable_const
  exact (Real.continuous_sqrt.measurable.comp (measurable_const.mul htime)).inv.mul
    (Real.continuous_exp.measurable.comp ((hspace.pow_const 2).neg.div
      (measurable_const.mul htime)))

private theorem integral_sq_convolutionKernel_slice {t x s : ℝ} :
    (∫ y, convolutionKernel t x (s, y) ^ 2) =
      (Ioo 0 t).indicator (fun s => (Real.sqrt Real.pi)⁻¹ / 2 *
        (Real.sqrt (t - s))⁻¹) s := by
  by_cases hs : s ∈ Ioo 0 t
  · have hlag : 0 < t - s := sub_pos.mpr hs.2
    simp only [convolutionKernel, ite_eq_left (show 0 < s ∧ s < t from hs),
      indicator_of_mem hs]
    rw [integral_sq_heatKernel_sub hlag]
    simp only [heatKernel, ite_eq_left (show 0 < 2 * (t - s) by positivity),
      zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
    rw [show 2 * Real.pi * (2 * (t - s)) = (4 * Real.pi) * (t - s) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)),
      show Real.sqrt 4 = 2 by
        convert Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ)) using 1; norm_num, mul_inv_rev, mul_inv_rev]
    ring
  · have hn : ¬(0 < s ∧ s < t) := hs
    simp [convolutionKernel, hn]

private theorem integrable_sq_convolutionKernel_slice (t x s : ℝ) :
    Integrable (fun y => convolutionKernel t x (s, y) ^ 2) := by
  by_cases hs : 0 < s ∧ s < t
  · have hlag := sub_pos.mpr hs.2
    have hsym (y : ℝ) : heatKernel (t - s) (y - x) = heatKernel (t - s) (x - y) := by
      rw [show y - x = -(x - y) by ring, heatKernel_neg]
    simpa only [convolutionKernel, ite_eq_left hs, hsym, pow_two] using
      integrable_heatKernel_mul_heatKernel hlag hlag x x
  · simp [convolutionKernel, hs]

theorem invSqrt_lag_interval {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    IntegrableOn (fun r => (Real.sqrt (c - r))⁻¹) (Ioo a b) ∧
      (∫ r in Ioo a b, (Real.sqrt (c - r))⁻¹) =
        2 * (Real.sqrt (c - a) - Real.sqrt (c - b)) := by
  have hp : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2) : ℝ)) volume
      (c - b) (c - a) := intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hi : IntegrableOn (fun r => (c - r) ^ (-(1 / 2) : ℝ)) (Ioo a b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp (by
      simpa only [sub_sub_cancel] using (hp.comp_sub_left c).symm)
  have heq : (fun r => (c - r) ^ (-(1 / 2) : ℝ)) =ᵐ[volume.restrict (Ioo a b)]
      fun r => (Real.sqrt (c - r))⁻¹ := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr => ?_
    dsimp only
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (sub_nonneg.mpr (hr.2.le.trans hbc))]
  refine ⟨hi.congr heq, ?_⟩
  rw [integral_congr_ae heq.symm, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (-(1 / 2) : ℝ)),
    integral_rpow (Or.inl (by norm_num : -1 < (-(1 / 2) : ℝ))),
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  ring

/-- The deterministic stochastic-convolution kernel has finite squared energy. -/
theorem integrable_sq_convolutionKernel {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Integrable (fun p => convolutionKernel t x p ^ 2) volume := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  refine (integrable_prod_iff ((measurable_convolutionKernel t x).pow_const 2).aestronglyMeasurable).mpr ⟨ae_of_all _ (integrable_sq_convolutionKernel_slice t x), ?_⟩
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ)), integral_sq_convolutionKernel_slice]
  exact (integrable_indicator_iff measurableSet_Ioo).mpr ((invSqrt_lag_interval ht le_rfl).1.const_mul _)

/-- The squared space-time heat-kernel mass for the variance-`t` normalization. -/
theorem integral_sq_convolutionKernel {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    (∫ p, convolutionKernel t x p ^ 2 ∂volume) = Real.sqrt t / Real.sqrt Real.pi := by
  have hi := integrable_sq_convolutionKernel ht x
  rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [integral_sq_convolutionKernel_slice]
  rw [integral_indicator measurableSet_Ioo,
    integral_const_mul, (invSqrt_lag_interval ht le_rfl).2, sub_zero, sub_self, Real.sqrt_zero, sub_zero]
  ring

/-- The terminal kernel with its input times restricted to those after an
intermediate time. -/
noncomputable def delayedConvolutionKernel (a t x : ℝ) (p : ℝ × ℝ) : ℝ :=
  if a < p.1 then convolutionKernel t x p else 0

theorem measurable_delayedConvolutionKernel (a t x : ℝ) :
    Measurable (delayedConvolutionKernel a t x) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (measurable_convolutionKernel t x) measurable_const

theorem integrable_sq_delayedConvolutionKernel {t : ℝ} (ht : 0 ≤ t) (a x : ℝ) :
    Integrable (fun p => delayedConvolutionKernel a t x p ^ 2) volume := by
  have h := (integrable_sq_convolutionKernel ht x).indicator
    (measurableSet_lt (f := fun _ : ℝ × ℝ => a) measurable_const measurable_fst)
  convert h using 1
  funext p
  by_cases hp : a < p.1 <;> simp [delayedConvolutionKernel, hp, Set.indicator]

private theorem integral_sq_delayedConvolutionKernel_slice {a t x s : ℝ} (ha : 0 ≤ a) :
    (∫ y, delayedConvolutionKernel a t x (s, y) ^ 2) =
      (Ioo a t).indicator (fun s => (Real.sqrt Real.pi)⁻¹ / 2 *
        (Real.sqrt (t - s))⁻¹) s := by
  by_cases hs : a < s
  · have hpos : 0 < s := ha.trans_lt hs
    simp only [delayedConvolutionKernel, ite_eq_left hs, integral_sq_convolutionKernel_slice]
    by_cases hst : s < t
    · rw [indicator_of_mem (show s ∈ Ioo 0 t from ⟨hpos, hst⟩),
        indicator_of_mem (show s ∈ Ioo a t from ⟨hs, hst⟩)]
    · simp [Set.indicator, hst]
  · simp [delayedConvolutionKernel, Set.indicator, hs]

/-- Noise arriving after an intermediate time contributes exactly the
squared kernel mass for the remaining time length. -/
theorem integral_sq_delayedConvolutionKernel {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (x : ℝ) :
    (∫ p, delayedConvolutionKernel a t x p ^ 2 ∂volume) =
      Real.sqrt (t - a) / Real.sqrt Real.pi := by
  have hi := integrable_sq_delayedConvolutionKernel (ha.trans hat) a x
  rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [integral_sq_delayedConvolutionKernel_slice ha]
  rw [integral_indicator measurableSet_Ioo,
    integral_const_mul, (invSqrt_lag_interval hat le_rfl).2, sub_self, Real.sqrt_zero, sub_zero]
  ring



private theorem integral_convolutionKernel_cross_slice {s t x y r : ℝ} (hst : s ≤ t) :
    (∫ z, convolutionKernel t x (r, z) * convolutionKernel s y (r, z)) =
      (Ioo 0 s).indicator (fun r => heatKernel (t - r + (s - r)) (x - y)) r := by
  by_cases hr : r ∈ Ioo 0 s
  · have hs : 0 < r ∧ r < s := hr
    have ht : 0 < r ∧ r < t := ⟨hr.1, hr.2.trans_le hst⟩
    have hsym (z : ℝ) : heatKernel (s - r) (y - z) = heatKernel (s - r) (z - y) := by
      rw [show z - y = -(y - z) by ring, heatKernel_neg]
    simp only [convolutionKernel, ite_eq_left hs, ite_eq_left ht, hsym, indicator_of_mem hr]
    exact integral_heatKernel_mul_heatKernel (sub_pos.mpr ht.2) (sub_pos.mpr hs.2) x y
  · simp [convolutionKernel, show ¬(0 < r ∧ r < s) from hr]

private theorem heatKernel_cross_slice_at_zero {s t r : ℝ} (hst : s ≤ t) :
    (Ioo 0 s).indicator (fun r => heatKernel (t - r + (s - r)) 0) r =
      (Ioo 0 s).indicator (fun r => (Real.sqrt Real.pi)⁻¹ / 2 *
        (Real.sqrt ((s + t) / 2 - r))⁻¹) r := by
  by_cases hr : r ∈ Ioo 0 s
  · simp only [indicator_of_mem hr]
    have hc : 0 < (s + t) / 2 - r := by linarith [hr.2]
    have heq : t - r + (s - r) = 2 * ((s + t) / 2 - r) := by ring
    rw [heq]
    simp only [heatKernel, ite_eq_left (show 0 < 2 * ((s + t) / 2 - r) by positivity),
      zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
    rw [show 2 * Real.pi * (2 * ((s + t) / 2 - r)) = (4 * Real.pi) * ((s + t) / 2 - r) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)),
      show Real.sqrt 4 = 2 by
        convert Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ)) using 1; norm_num,
      mul_inv_rev, mul_inv_rev]
    ring
  · simp [hr]

private theorem integrable_convolutionKernel_mul {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x y : ℝ) : Integrable (fun p => convolutionKernel t x p * convolutionKernel s y p) volume := by
  have hsum := ((integrable_sq_convolutionKernel ht x).add
    (integrable_sq_convolutionKernel hs y)).const_mul (1 / 2)
  refine hsum.mono' (((measurable_convolutionKernel t x).mul
    (measurable_convolutionKernel s y)).aestronglyMeasurable) (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact le_of_sub_nonneg (by
    dsimp
    nlinarith [sq_nonneg (|convolutionKernel t x p| - |convolutionKernel s y p|),
      sq_abs (convolutionKernel t x p), sq_abs (convolutionKernel s y p)])

/-- The exact space-time inner product of the two time-truncated kernels at
a common spatial point. -/
theorem integral_convolutionKernel_cross_time {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : ℝ) :
    (∫ p, convolutionKernel t x p * convolutionKernel s x p ∂volume) =
      (Real.sqrt ((s + t) / 2) - Real.sqrt ((s + t) / 2 - s)) / Real.sqrt Real.pi := by
  have hi := integrable_convolutionKernel_mul hs (hs.trans hst) x x
  rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [integral_convolutionKernel_cross_slice hst, sub_self, heatKernel_cross_slice_at_zero hst]
  rw [integral_indicator measurableSet_Ioo, integral_const_mul,
    (invSqrt_lag_interval hs (show s ≤ (s + t) / 2 by linarith)).2, sub_zero]
  ring

private theorem sq_sub_convolutionKernel_eq (s t x y : ℝ) (p : ℝ × ℝ) :
    (convolutionKernel t x p - convolutionKernel s y p) ^ 2 =
      (convolutionKernel t x p ^ 2 + convolutionKernel s y p ^ 2) -
        2 * (convolutionKernel t x p * convolutionKernel s y p) := by ring

theorem integrable_sq_sub_convolutionKernel {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x y : ℝ) :
    Integrable (fun p => (convolutionKernel t x p - convolutionKernel s y p) ^ 2) volume := by
  simp_rw [sq_sub_convolutionKernel_eq]
  exact ((integrable_sq_convolutionKernel ht x).add (integrable_sq_convolutionKernel hs y)).sub
    ((integrable_convolutionKernel_mul hs ht x y).const_mul 2)

/-- The temporal (L^2) increment of the kernel is bounded by the square
root of the time difference. -/
theorem integral_sq_sub_convolutionKernel_time_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : ℝ) :
    (∫ p, (convolutionKernel t x p - convolutionKernel s x p) ^ 2 ∂volume) ≤
      (2 * Real.sqrt ((t - s) / 2)) / Real.sqrt Real.pi := by
  have ht := hs.trans hst
  have hts := integrable_convolutionKernel_mul hs ht x x
  have h₁ := integrable_sq_convolutionKernel ht x
  have h₂ := integrable_sq_convolutionKernel hs x
  simp_rw [sq_sub_convolutionKernel_eq]
  have hsplit := integral_sub (h₁.add h₂) (hts.const_mul 2)
  simp only [Pi.add_apply] at hsplit
  rw [hsplit, show (∫ p, convolutionKernel t x p ^ 2 + convolutionKernel s x p ^ 2 ∂volume) =
    (∫ p, convolutionKernel t x p ^ 2 ∂volume) +
      (∫ p, convolutionKernel s x p ^ 2 ∂volume) from integral_add h₁ h₂, integral_const_mul,
    integral_sq_convolutionKernel ht, integral_sq_convolutionKernel hs,
    integral_convolutionKernel_cross_time hs hst]
  have hsq : Real.sqrt t + Real.sqrt s ≤ 2 * Real.sqrt ((s + t) / 2) := by
    have h₃ := Real.sq_sqrt (show 0 ≤ (s + t) / 2 by positivity)
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [Real.sq_sqrt ht, Real.sq_sqrt hs,
      sq_nonneg (Real.sqrt t - Real.sqrt s)]
  have heq : (s + t) / 2 - s = (t - s) / 2 := by ring
  rw [heq]
  have hbound := div_le_div_of_nonneg_right hsq (Real.sqrt_nonneg Real.pi)
  linarith [show (Real.sqrt t + Real.sqrt s) / Real.sqrt Real.pi =
    Real.sqrt t / Real.sqrt Real.pi + Real.sqrt s / Real.sqrt Real.pi by ring,
    show (2 * Real.sqrt ((s + t) / 2)) / Real.sqrt Real.pi =
      2 * (Real.sqrt ((s + t) / 2) / Real.sqrt Real.pi) by ring,
    show (Real.sqrt ((s + t) / 2) - Real.sqrt ((t - s) / 2)) / Real.sqrt Real.pi =
      Real.sqrt ((s + t) / 2) / Real.sqrt Real.pi -
        Real.sqrt ((t - s) / 2) / Real.sqrt Real.pi by ring,
    show (2 * Real.sqrt ((t - s) / 2)) / Real.sqrt Real.pi =
      2 * (Real.sqrt ((t - s) / 2) / Real.sqrt Real.pi) by ring]

private theorem integral_convolutionKernel_cross_space_eq {t : ℝ} (ht : 0 ≤ t)
    (x y : ℝ) :
    (∫ p, convolutionKernel t x p * convolutionKernel t y p ∂volume) =
      ∫ r in Ioo 0 t, heatKernel (t - r + (t - r)) (x - y) := by
  have hi := integrable_convolutionKernel_mul ht ht x y
  rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [integral_convolutionKernel_cross_slice le_rfl]
  rw [integral_indicator measurableSet_Ioo]

/-- Spatial shifts at fixed time are continuous in the squared space-time
kernel distance. -/
theorem continuous_integral_sq_sub_convolutionKernel_space {t : ℝ} (ht : 0 ≤ t)
    (y : ℝ) :
    Continuous (fun x => ∫ p, (convolutionKernel t x p - convolutionKernel t y p) ^ 2 ∂volume) := by
  have heq (x : ℝ) :
      (∫ p, (convolutionKernel t x p - convolutionKernel t y p) ^ 2 ∂volume) =
        2 * (Real.sqrt t / Real.sqrt Real.pi) -
          2 * ∫ r in Ioo 0 t, heatKernel (t - r + (t - r)) (x - y) := by
    have h₁ := integrable_sq_convolutionKernel ht x
    have h₂ := integrable_sq_convolutionKernel ht y
    have hsplit := integral_sub (h₁.add h₂) ((integrable_convolutionKernel_mul ht ht x y).const_mul 2)
    simp only [Pi.add_apply] at hsplit
    simp_rw [sq_sub_convolutionKernel_eq]
    rw [hsplit, integral_add h₁ h₂, integral_const_mul, integral_sq_convolutionKernel ht,
      integral_sq_convolutionKernel ht, integral_convolutionKernel_cross_space_eq ht]
    ring
  simp_rw [heq]
  apply continuous_const.sub (continuous_const.mul ?_)
  apply continuous_iff_continuousAt.mpr
  intro x
  have hbound :
      IntegrableOn (fun r => heatKernel (t - r + (t - r)) 0) (Ioo 0 t) := by
    apply (integrable_indicator_iff measurableSet_Ioo).mp
    change Integrable (fun r : ℝ =>
      (Ioo 0 t).indicator (fun r => heatKernel (t - r + (t - r)) 0) r)
    simp_rw [heatKernel_cross_slice_at_zero (s := t) (t := t) le_rfl]
    rw [show (t + t) / 2 = t by ring]
    exact (integrable_indicator_iff measurableSet_Ioo).mpr
      ((invSqrt_lag_interval ht le_rfl).1.const_mul _)
  refine continuousAt_of_dominated ?_ ?_ hbound ?_
  · refine Eventually.of_forall fun x' => Measurable.aestronglyMeasurable ?_
    unfold heatKernel
    have hl : Measurable fun r : ℝ => t - r + (t - r) := by fun_prop
    refine Measurable.ite (measurableSet_lt measurable_const hl) ?_ measurable_const
    exact (Real.continuous_sqrt.measurable.comp (measurable_const.mul hl)).inv.mul
      (Real.continuous_exp.measurable.comp (measurable_const.div (measurable_const.mul hl)))
  · exact Eventually.of_forall fun x' =>
      (ae_restrict_mem measurableSet_Ioo).mono fun r hr => by
        rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
        have hlag : 0 < t - r + (t - r) := by linarith [hr.2]
        exact heatKernel_le_at_zero hlag _
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr => ?_
    have hlag : 0 < t - r + (t - r) := by linarith [hr.2]
    exact ((continuous_heatKernel hlag).comp (continuous_id.sub continuous_const)).continuousAt

end SheTheorem
