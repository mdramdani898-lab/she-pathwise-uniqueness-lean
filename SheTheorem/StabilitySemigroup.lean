module

public import SheTheorem.WeightConvolution
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
open Real MeasureTheory Filter Topology Set
noncomputable section
namespace SheTheorem
variable {a t : ℝ}

/-- Scaling fixes the Gaussian measure and makes the zero-time value the identity. -/
def heatAverage (f : ℝ → ℝ) (t x : ℝ) := ∫ z, heatKernel 1 z * f (x - √t * z)

@[simp] theorem heatAverage_zero (f : ℝ → ℝ) (x : ℝ) : heatAverage f 0 x = f x := by
  simp only [heatAverage,Real.sqrt_zero,zero_mul,sub_zero,integral_mul_const,
    heatKernel_mass zero_lt_one,one_mul]

theorem heatKernel_scale (ht : 0 < t) (z : ℝ) :
    heatKernel t (√t * z) = (√t)⁻¹ * heatKernel 1 z := by
  rw [heatKernel,ite_eq_left ht,heatKernel,ite_eq_left zero_lt_one,
    Real.sqrt_mul (by positivity : 0 ≤ 2*π),mul_inv,mul_pow,Real.sq_sqrt ht.le,
    show -(t * z^2) / (2*t) = -(z^2)/(2*1) by field_simp]
  simp only [mul_one]
  ac_rfl

theorem heatAverage_eq (f : ℝ → ℝ) (ht : 0 < t) (x : ℝ) :
    heatAverage f t x = ∫ z, heatKernel t z * f (x-z) := by
  have h := Measure.integral_comp_mul_left (fun y => heatKernel t y * f (x-y)) (√t)
  simp only [heatKernel_scale ht,mul_assoc,integral_const_mul,smul_eq_mul,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr ht))] at h
  exact mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.mpr ht).ne') h

theorem heatAverage_eq_sub (f : ℝ → ℝ) (ht : 0 < t) (x : ℝ) :
    heatAverage f t x = ∫ y, heatKernel t (x-y) * f y := by
  rw [heatAverage_eq f ht,← integral_sub_left_eq_self
    (fun z => heatKernel t z * f (x-z)) volume x]
  simp only [sub_sub_cancel]

theorem continuous_heatAverage_weight (ha : 0 ≤ a) (x : ℝ) :
    Continuous fun t => heatAverage (stabilityWeight a) t x := by
  unfold heatAverage
  apply continuous_of_dominated (bound := heatKernel 1) _ _ (heatKernel_integrable zero_lt_one)
  · filter_upwards [] with z
    exact continuous_const.mul ((continuous_stabilityWeight a).comp
      (continuous_const.sub (Real.continuous_sqrt.mul continuous_const)))
  · intro t
    exact ((continuous_heatKernel zero_lt_one).mul ((continuous_stabilityWeight a).comp
      (continuous_const.sub (continuous_const.mul continuous_id')))).aestronglyMeasurable
  · intro t
    filter_upwards [] with z
    rw [norm_mul,Real.norm_eq_abs (heatKernel 1 z),abs_of_pos (heatKernel_pos zero_lt_one z)]
    exact mul_le_of_le_one_right (heatKernel_nonneg _ _) (norm_stabilityWeight_le ha _)

theorem hasDerivAt_heatAverage_weight (ha : 0 ≤ a) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => heatAverage (stabilityWeight a) s x)
      ((1/2) * heatAverage (weightDD a) t x) t := by
  rw [heatAverage_eq _ ht]
  apply (hasDerivAt_weightConvolution ha ht x).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact heatAverage_eq _ hs x

theorem heatAverage_weightDD_le (ha : 0 ≤ a) (ht : 0 < t) (x : ℝ) :
    heatAverage (weightDD a) t x ≤ a^2 * heatAverage (stabilityWeight a) t x := by
  rw [heatAverage_eq _ ht,heatAverage_eq _ ht,← integral_const_mul]
  refine integral_mono (integrable_heatWeightDD ha ht x)
    ((integrable_heatWeight ha ht x).const_mul _) (fun z => ?_)
  rw [mul_left_comm (a^2)]
  exact mul_le_mul_of_nonneg_left (weightDD_upper ha _) (heatKernel_nonneg _ _)

/-- Exponential comparison up to the closed left endpoint. -/
theorem antitoneOn_discounted {f g : ℝ → ℝ} {c : ℝ} (hc : ContinuousOn f (Ici 0))
    (hd : ∀ s, 0 < s → HasDerivAt f (g s) s) (hle : ∀ s, 0 < s → g s ≤ c * f s) :
    AntitoneOn (fun s => exp (-c * s) * f s) (Ici 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s => exp (-c*s) * (g s - c*f s))
    (convex_Ici _) ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id')).continuousOn.mul hc)
  · rw [interior_Ici]
    intro s hs
    refine HasDerivAt.hasDerivWithinAt ?_
    refine ((((hasDerivAt_id' s).const_mul (-c)).exp).mul (hd s hs)).congr_deriv ?_
    ring
  · rw [interior_Ici]
    exact fun s hs => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (hle s hs))

theorem heatAverage_weight_antitone (ha : 0 ≤ a) (x : ℝ) :
    AntitoneOn (fun s => exp (-(a^2/2) * s) * heatAverage (stabilityWeight a) s x) (Ici 0) := by
  apply antitoneOn_discounted (g := fun s => (1/2) * heatAverage (weightDD a) s x)
    (continuous_heatAverage_weight ha x).continuousOn (fun _ hs => hasDerivAt_heatAverage_weight ha hs x)
  intro s hs
  linarith [heatAverage_weightDD_le ha hs x]

/-- Lemma 2.5, (25), for all nonnegative lags, including zero. -/
theorem heatAverage_stabilityWeight_le (ha : 0 ≤ a) (ht : 0 ≤ t) (x : ℝ) :
    heatAverage (stabilityWeight a) t x ≤ exp (a^2*t/2) * stabilityWeight a x := by
  have h := heatAverage_weight_antitone ha x (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simp only [mul_zero,exp_zero,one_mul,heatAverage_zero,neg_mul,Real.exp_neg] at h
  rw [show a^2*t/2 = a^2/2*t by ring]
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mp h

theorem integral_heatKernel_stabilityWeight_le (ha : 0 ≤ a) (ht : 0 < t) (x : ℝ) :
    (∫ y, heatKernel t (x-y) * stabilityWeight a y) ≤ exp (a^2*t/2) * stabilityWeight a x := by
  rw [← heatAverage_eq_sub _ ht]
  exact heatAverage_stabilityWeight_le ha ht.le x

/-- The raw positive-time convolution tends to its initial weight. -/
theorem tendsto_heatKernel_stabilityWeight (ha : 0 ≤ a) (x : ℝ) :
    Tendsto (fun t => ∫ y, heatKernel t (x-y) * stabilityWeight a y) (𝓝[>] 0)
      (𝓝 (stabilityWeight a x)) := by
  have h := (continuous_heatAverage_weight ha x).continuousAt (x := 0)
  rw [ContinuousAt,heatAverage_zero] at h
  apply (h.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact heatAverage_eq_sub _ hs x

/-- Positive-time equation in the original integration variable. -/
theorem hasDerivAt_integral_heatKernel_stabilityWeight (ha : 0 ≤ a) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => ∫ y, heatKernel s (x-y) * stabilityWeight a y)
      ((1/2) * ∫ y, heatKernel t (x-y) * deriv (deriv (stabilityWeight a)) y) t := by
  have he : deriv (deriv (stabilityWeight a)) = weightDD a := by
    rw [show deriv (stabilityWeight a) = weightD a from
      funext fun z => (hasDerivAt_stabilityWeight a z).deriv]
    exact funext fun z => (hasDerivAt_weightD a z).deriv
  rw [he,← heatAverage_eq_sub _ ht]
  apply (hasDerivAt_heatAverage_weight ha ht x).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact (heatAverage_eq_sub _ hs x).symm

end SheTheorem
