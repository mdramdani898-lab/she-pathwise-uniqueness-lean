module

public import SheTheorem.KernelDomination
public import SheTheorem.StabilityDerivatives
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
open MeasureTheory Real Filter Topology Set
noncomputable section
namespace SheTheorem
variable {a t : ℝ}

theorem continuous_weightD (a : ℝ) : Continuous (weightD a) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_weightD a x).continuousAt

theorem continuous_weightDD (a : ℝ) : Continuous (weightDD a) := by
  have hc : Continuous smoothRadius :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_smoothRadius x).continuousAt
  exact (continuous_stabilityWeight a).mul
    ((continuous_const.mul ((continuous_id'.div hc fun x => (smoothRadius_pos x).ne').pow 2)).sub
      (continuous_const.div (hc.pow 3) fun x => pow_ne_zero _ (smoothRadius_pos x).ne'))

private theorem int_shift {f g : ℝ → ℝ} {c : ℝ} (hf : Integrable f)
    (hg : Continuous g) (hb : ∀ z, ‖g z‖ ≤ c) (x : ℝ) :
    Integrable (fun z => f z * g (x-z)) :=
  hf.mul_bdd (hg.comp (continuous_const.sub continuous_id')).aestronglyMeasurable
    (Eventually.of_forall fun z => hb (x-z))

theorem integrable_heatWeight (ha : 0 ≤ a) (ht : 0 < t) (x : ℝ) :
    Integrable (fun z => heatKernel t z * stabilityWeight a (x-z)) :=
  int_shift (heatKernel_integrable ht) (continuous_stabilityWeight a) (norm_stabilityWeight_le ha) x

theorem integrable_heatWeightDD (ha : 0 ≤ a) (ht : 0 < t) (x : ℝ) :
    Integrable (fun z => heatKernel t z * weightDD a (x-z)) :=
  int_shift (heatKernel_integrable ht) (continuous_weightDD a) (norm_weightDD_le ha) x

/-- Transfer one spatial derivative to the reflected factor by whole-line IBP. -/
private theorem moveD {f f' g g' : ℝ → ℝ} {b c : ℝ}
    (hf : ∀ z, HasDerivAt f (f' z) z) (hg : ∀ z, HasDerivAt g (g' z) z)
    (hfi : Integrable f) (hfi' : Integrable f') (hc : Continuous g')
    (hb : ∀ z, ‖g z‖ ≤ b) (hb' : ∀ z, ‖g' z‖ ≤ c) (x : ℝ) :
    (∫ z, f' z * g (x-z)) = ∫ z, f z * g' (x-z) := by
  have hgc : Continuous g :=
    continuous_iff_continuousAt.mpr fun z => (hg z).continuousAt
  have hd (z : ℝ) : HasDerivAt (fun w => g (x-w)) (-g' (x-z)) z := by
    simpa only [Function.comp_def, mul_neg_one] using
      (hg (x-z)).comp z ((hasDerivAt_id' z).const_sub x)
  have hi : Integrable (fun z => f z * -g' (x-z)) := by
    simp only [mul_neg]
    exact (int_shift hfi hc hb' x).neg
  have he := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := f) (u' := f') (v := fun z => g (x-z)) (v' := fun z => -g' (x-z))
    (fun z _ => hf z) (fun z _ => hd z) hi
    (int_shift hfi' hgc hb x) (int_shift hfi hgc hb x)
  simpa only [mul_neg,integral_neg,neg_inj] using he.symm

theorem weightConvolution_ibp (ha : 0 ≤ a) (ht : 0 < t) (x : ℝ) :
    (∫ z, kernelDD t z * stabilityWeight a (x-z)) =
      ∫ z, heatKernel t z * weightDD a (x-z) := by
  refine (moveD (hasDerivAt_kernelD ht) (hasDerivAt_stabilityWeight a)
    (integrable_kernelD ht) (integrable_kernelDD ht) (continuous_weightD a)
    (norm_stabilityWeight_le ha) (norm_weightD_le ha) x).trans ?_
  exact moveD (f' := kernelD t) (hasDerivAt_heatKernel ht) (hasDerivAt_weightD a)
    (heatKernel_integrable ht) (integrable_kernelD ht) (continuous_weightDD a)
    (norm_weightD_le ha) (norm_weightDD_le ha) x

/-- Differentiate the actual Gaussian convolution at positive time. -/
theorem hasDerivAt_weightConvolution (ha : 0 ≤ a) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => ∫ z, heatKernel s z * stabilityWeight a (x-z))
      ((1/2) * ∫ z, heatKernel t z * weightDD a (x-z)) t := by
  let F := fun s z => heatKernel s z * stabilityWeight a (x-z)
  let D := fun s z => (1/2) * kernelDD s z * stabilityWeight a (x-z)
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (integrable_heatWeight ha hs x).aestronglyMeasurable
  have hd : AEStronglyMeasurable (D t) volume :=
    (((continuous_const.mul (continuous_kernelDD ht))).mul
      ((continuous_stabilityWeight a).comp (continuous_const.sub continuous_id'))).aestronglyMeasurable
  have hb : ∀ᵐ z ∂(volume : Measure ℝ), ∀ s ∈ Ioo (t/2) (2*t), ‖D s z‖ ≤ kernelEnvelope t z := by
    filter_upwards [] with z s hs
    dsimp only [D]
    rw [norm_mul,norm_mul]
    refine (mul_le_of_le_one_right (by positivity) (norm_stabilityWeight_le ha _)).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : ‖(1/2:ℝ)‖ ≤ 1)).trans
      (kernelDD_dom ht hs z)
  have hdiff : ∀ᵐ z ∂(volume : Measure ℝ), ∀ s ∈ Ioo (t/2) (2*t),
      HasDerivAt (fun r => F r z) (D s z) s :=
    Eventually.of_forall fun z s hs =>
      (hasDerivAt_heatKernel_time ((half_pos ht).trans hs.1) z).mul_const _
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (half_lt_self ht) (by linarith : t < 2*t)) hm
    (integrable_heatWeight ha ht x) hd hb (integrable_kernelEnvelope ht) hdiff).2
  refine h.congr_deriv ?_
  simp only [D,mul_assoc,integral_const_mul,weightConvolution_ibp ha ht]

end SheTheorem
