module

/- Spatial first derivative adapted from SBM/HeatKernelEstimates.lean (118–134) at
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
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
open Real Filter Topology
noncomputable section
namespace SheTheorem

theorem hasDerivAt_heatKernel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (heatKernel t) (-(x / t) * heatKernel t x) x := by
  have he : HasDerivAt (fun y : ℝ => -(y ^ 2) / (2 * t)) (-(2 * x) / (2 * t)) x :=
    (((hasDerivAt_id x).pow 2).neg.div_const (2 * t)).congr_deriv (by simp)
  have hk : heatKernel t = fun y =>
      (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(y ^ 2) / (2 * t)) :=
    funext fun y => by rw [heatKernel, ite_eq_left ht]
  rw [hk]
  refine (he.exp.const_mul ((Real.sqrt (2 * Real.pi * t))⁻¹)).congr_deriv ?_
  have h : -(2 * x) / (2 * t) = -(x / t) := by ring
  dsimp only
  rw [h]
  ring

theorem deriv_heatKernel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (heatKernel t) x = -(x / t) * heatKernel t x :=
  (hasDerivAt_heatKernel ht x).deriv
def kernelD (t x : ℝ) := -(x / t) * heatKernel t x
def kernelDD (t x : ℝ) := (x ^ 2 / t ^ 2 - 1 / t) * heatKernel t x

theorem hasDerivAt_kernelD {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (kernelD t) (kernelDD t x) x := by
  refine (((hasDerivAt_id' x).div_const t).neg.mul
    (hasDerivAt_heatKernel ht x)).congr_deriv ?_
  unfold kernelDD
  simp only [Pi.neg_apply]
  ring

theorem hasDerivAt_heatKernel_time {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => heatKernel s x) ((1/2) * kernelDD t x) t := by
  have hroot := (Real.sqrt_pos.mpr ht).ne'
  have hn : HasDerivAt (fun s : ℝ => (√s)⁻¹) (-(√t)⁻¹ / (2*t)) t := by
    refine ((Real.hasDerivAt_sqrt ht.ne').inv hroot).congr_deriv ?_
    field_simp
    nlinarith [Real.sq_sqrt ht.le]
  have he : HasDerivAt (fun s : ℝ => -(x^2) / (2*s)) (x^2 / (2*t^2)) t := by
    refine ((hasDerivAt_const t (-(x^2))).div ((hasDerivAt_id' t).const_mul 2)
      (by dsimp; positivity)).congr_deriv ?_
    ring
  refine (((hn.const_mul (√(2*π))⁻¹).mul he.exp).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [kernelDD,heatKernel,ite_eq_left ht,Real.sqrt_mul (by positivity : 0 ≤ 2*π),mul_inv]
    ring
  · filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [heatKernel,ite_eq_left (show 0 < s from hs),Real.sqrt_mul (by positivity : 0 ≤ 2*π),mul_inv]
    rfl

theorem heatKernel_heatEquation {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s => heatKernel s x) t = (1/2) * deriv (deriv (heatKernel t)) x := by
  rw [(hasDerivAt_heatKernel_time ht x).deriv,
    show deriv (heatKernel t) = kernelD t from funext (deriv_heatKernel ht),
    (hasDerivAt_kernelD ht x).deriv]

end SheTheorem
