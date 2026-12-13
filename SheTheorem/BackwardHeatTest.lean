module
public import SheTheorem.MovingWeakEquation

@[expose] public section
open Topology Filter MeasureTheory Set Real
open scoped NNReal ContDiff
noncomputable section
namespace SheTheorem.SmoothTest

def dx (φ : SmoothTest) : SmoothTest :=
  ⟨deriv φ.val,(contDiff_infty_iff_deriv.mp φ.smooth).2,φ.compact.deriv⟩

def tempered (φ : SmoothTest) : CTem where
  toContinuousMap := ⟨φ.val,φ.smooth.continuous⟩
  bounded μ := by
    obtain ⟨M,hM⟩ := φ.compact.exists_bound_of_continuous φ.smooth.continuous
    refine ⟨M,fun x => ?_⟩
    apply le_trans _ (hM x)
    exact mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr μ.property.le) (abs_nonneg _)))

def flow (φ : SmoothTest) (t x : ℝ) : ℝ := heatAverage φ.val t x

@[simp] theorem flow_zero (φ : SmoothTest) (x : ℝ) : φ.flow 0 x = φ x := heatAverage_zero _ _

theorem continuous_flow (φ : SmoothTest) : Continuous (Function.uncurry φ.flow) := by
  have hc := (CTem.continuous_path_eval (CTem.continuous_heat_path φ.tempered)).comp
    ((continuous_real_toNNReal.comp (continuous_fst (Y := ℝ))).prodMk continuous_snd)
  refine hc.congr ?_
  intro p
  change heatAverage φ.val (p.1.toNNReal : ℝ) p.2 = heatAverage φ.val p.1 p.2
  rcases le_total 0 p.1 with h|h
  · rw [Real.coe_toNNReal _ h]
  simp [heatAverage,Real.sqrt_eq_zero_of_nonpos h,max_eq_right h]

theorem flow_dx (φ : SmoothTest) (t x : ℝ) :
    HasDerivAt (φ.flow t) (φ.dx.flow t x) x := by
  let G := fun w z => heatKernel 1 z * φ (w - √t * z)
  let D := fun w z => heatKernel 1 z * φ.dx (w - √t * z)
  have hc (w) : Continuous (G w) := (continuous_heatKernel zero_lt_one).mul
    (φ.smooth.continuous.comp (continuous_const.sub (continuous_const.mul continuous_id')))
  have hd (w) : Continuous (D w) := (continuous_heatKernel zero_lt_one).mul
    (φ.dx.smooth.continuous.comp (continuous_const.sub (continuous_const.mul continuous_id')))
  obtain ⟨A,hA⟩ := φ.compact.exists_bound_of_continuous φ.smooth.continuous
  obtain ⟨B,hB⟩ := φ.dx.compact.exists_bound_of_continuous φ.dx.smooth.continuous
  have hi : Integrable (G x) := by
    refine ((heatKernel_integrable zero_lt_one).norm.mul_const A).mono'
      (hc x).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    unfold G
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hA _) (norm_nonneg _)
  have hb : ∀ᵐ z ∂(volume : Measure ℝ), ∀ w ∈ univ, ‖D w z‖ ≤ ‖heatKernel 1 z‖ * B := by
    filter_upwards [] with z w _
    unfold D
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  have hdiff : ∀ᵐ z ∂(volume : Measure ℝ), ∀ w ∈ univ, HasDerivAt (fun s => G s z) (D w z) w := by
    filter_upwards [] with z w _
    have h := ((contDiff_infty_iff_deriv.mp φ.smooth).1 (w - √t*z)).hasDerivAt.comp w
      ((hasDerivAt_id' w).sub_const (√t*z))
    rw [mul_one] at h
    exact h.const_mul _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (univ_mem (f := 𝓝 x))
    (Eventually.of_forall fun w => (hc w).aestronglyMeasurable) hi
    (hd x).aestronglyMeasurable hb ((heatKernel_integrable zero_lt_one).norm.mul_const B) hdiff).2

theorem smooth_flow (φ : SmoothTest) (t : ℝ) : ContDiff ℝ ∞ (φ.flow t) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing φ with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact φ.continuous_flow.comp (continuous_const.prodMk continuous_id)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun x => (φ.flow_dx t x).differentiableAt,by simp,?_⟩
    rw [show deriv (φ.flow t) = φ.dx.flow t from funext fun x => (φ.flow_dx t x).deriv]
    exact ih φ.dx

/-- Positive-time heat equation for a compact test. Two integrations by
parts move the kernel derivatives onto the test. -/
theorem flow_dt (φ : SmoothTest) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => φ.flow s x) ((1/2) * φ.dx.dx.flow t x) t := by
  let G := fun s y => heatKernel s (y-x) * φ y
  let D := fun s y => (1/2) * kernelDD s (y-x) * φ y
  have eq (ψ : SmoothTest) (s : ℝ) (hs : 0 < s) :
      ψ.flow s x = ∫ y, heatKernel s (y-x) * ψ y := by
    rw [flow,heatAverage_eq_sub _ hs]
    simp_rw [show ∀ y, y-x = -(x-y) by intro y; ring,heatKernel_neg]
  have hi (s : ℝ) (hs : 0 < s) : Integrable (G s) :=
    (((continuous_heatKernel hs).comp (continuous_id'.sub continuous_const)).mul
      φ.smooth.continuous).integrable_of_hasCompactSupport
        (φ.compact.mul_left (f := fun y => heatKernel s (y-x)))
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (G s) volume := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hi s hs).aestronglyMeasurable
  have hd : AEStronglyMeasurable (D t) volume :=
    ((continuous_const.mul ((continuous_kernelDD ht).comp
      (continuous_id'.sub continuous_const))).mul φ.smooth.continuous).aestronglyMeasurable
  obtain ⟨C,_,hC⟩ := CTem.envelope_gaussian ht
  have hb : ∀ᵐ y ∂(volume : Measure ℝ), ∀ s ∈ Ioo (t/2) (2*t), ‖D s y‖ ≤ C * ‖G (4*t) y‖ := by
    filter_upwards [] with y s hs
    simp only [D,G,norm_mul,Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    rw [← mul_assoc C]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (norm_nonneg _) (by norm_num : ‖(1/2:ℝ)‖ ≤ 1)).trans
        ((kernelDD_dom ht hs _).trans (hC _))) (norm_nonneg _)
  have hdiff : ∀ᵐ y ∂(volume : Measure ℝ), ∀ s ∈ Ioo (t/2) (2*t),
      HasDerivAt (fun r => G r y) (D s y) s :=
    Eventually.of_forall fun _ _ hs =>
      (hasDerivAt_heatKernel_time ((half_pos ht).trans hs.1) _).mul_const _
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (half_lt_self ht) (by linarith : t < 2*t)) hm
    (hi t ht) hd hb ((hi (4*t) (by positivity)).norm.const_mul C) hdiff).2
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [D,mul_assoc,integral_const_mul,CTem.pair_kernel_ibp ht φ x,eq _ t ht]
    rfl
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact eq _ _ hs

end SheTheorem.SmoothTest
