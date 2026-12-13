module
public import SheTheorem.TemperedHeatPairing

@[expose] public section
open Topology Filter MeasureTheory Set Real
open scoped NNReal
noncomputable section
namespace SheTheorem.CTem

theorem hasDerivAt_pair_heat (f : CTem) (φ : SmoothTest) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => spacePair (heatAverage f s) φ.val)
      ((1/2) * spacePair (heatAverage f t) φ.second) t := by
  let F := fun s (z : ℝ × ℝ) => heatKernel s (z.1-z.2) * f z.2 * φ z.1
  let D := fun s (z : ℝ × ℝ) => (1/2) * kernelDD s (z.1-z.2) * f z.2 * φ z.1
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  have hi (s : ℝ) (hs : 0 < s) : Integrable (F s) μ :=
    f.integrable_pair_kernel hs φ.smooth.continuous φ.compact
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) μ := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hi s hs).aestronglyMeasurable
  have hd : AEStronglyMeasurable (D t) μ :=
    (((continuous_const.mul ((continuous_kernelDD ht).comp
      (continuous_fst.sub continuous_snd))).mul (f.toContinuousMap.continuous.comp
        continuous_snd)).mul (φ.smooth.continuous.comp continuous_fst)).aestronglyMeasurable
  obtain ⟨C,_,hC⟩ := envelope_gaussian ht
  have hb : ∀ᵐ z ∂μ, ∀ s ∈ Ioo (t/2) (2*t), ‖D s z‖ ≤ C * ‖F (4*t) z‖ := by
    filter_upwards [] with z s hs
    dsimp only [D,F]
    simp only [norm_mul,Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    rw [← mul_assoc C,← mul_assoc C]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : ‖(1/2:ℝ)‖ ≤ 1)).trans
      ((kernelDD_dom ht hs _).trans (hC _))
  have hdiff : ∀ᵐ z ∂μ, ∀ s ∈ Ioo (t/2) (2*t),
      HasDerivAt (fun r => F r z) (D s z) s :=
    Eventually.of_forall fun z _ hs =>
      ((hasDerivAt_heatKernel_time ((half_pos ht).trans hs.1) _).mul_const _).mul_const _
  obtain ⟨hint,hdiff'⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (half_lt_self ht) (by linarith : t < 2*t)) hm
    (hi t ht) hd hb ((hi (4*t) (by positivity)).norm.const_mul C) hdiff
  refine (hdiff'.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [integral_prod_symm _ hint, f.pair_kernel_eq ht φ.second_continuous φ.compact.deriv.deriv,
      integral_prod_symm _ (f.integrable_pair_kernel ht φ.second_continuous φ.compact.deriv.deriv),
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    change (∫ x, 1/2 * kernelDD t (x-y) * f y * φ x) =
      1/2 * ∫ x, heatKernel t (x-y) * f y * φ.second x
    simp_rw [show ∀ x, (1/2:ℝ) * kernelDD t (x-y) * f y * φ x =
      1/2 * (f y * (kernelDD t (x-y) * φ x)) by intro x; ring,
      show ∀ x, heatKernel t (x-y) * f y * φ.second x =
        f y * (heatKernel t (x-y) * φ.second x) by intro x; ring,
      integral_const_mul,pair_kernel_ibp ht φ y]
  · filter_upwards [Ioi_mem_nhds ht] with s hs
    exact f.pair_kernel_eq hs φ.smooth.continuous φ.compact

/-- Test the deterministic heat orbit started at time d. The integral
includes the zero-lag limit through continuity, not differentiation at zero. -/
theorem heat_weak_interval (f : CTem) (φ : SmoothTest) {d r : ℝ} (h : d ≤ r) :
    IntegrableOn (fun q : ℝ => (1/2:ℝ) *
      spacePair (heat (q-d).toNNReal f) φ.second) (Ioc d r) ∧
    spacePair (heat (r-d).toNNReal f) φ.val - spacePair f φ.val =
      ∫ q in Ioc d r, (1/2:ℝ) * spacePair (heat (q-d).toNNReal f) φ.second := by
  let g (q : ℝ) := spacePair (heat (q-d).toNNReal f) φ.val
  let g' (q : ℝ) := (1/2:ℝ) * spacePair (heat (q-d).toNNReal f) φ.second
  have hc : Continuous g := (continuous_pair_heat f φ.smooth.continuous φ.compact).comp
    (continuous_real_toNNReal.comp (continuous_id'.sub continuous_const))
  have hc' : Continuous g' := continuous_const.mul
    ((continuous_pair_heat f φ.second_continuous φ.compact.deriv.deriv).comp
      (continuous_real_toNNReal.comp (continuous_id'.sub continuous_const)))
  have hd (q : ℝ) (hq : q ∈ Ioo d r) : HasDerivAt g (g' q) q := by
    have hp := sub_pos.mpr hq.1
    have hw := (f.hasDerivAt_pair_heat φ hp).comp q ((hasDerivAt_id' q).sub_const d)
    rw [mul_one] at hw
    have eq (z : ℝ) (hz : d < z) : (fun x => heat (z-d).toNNReal f x) =
        heatAverage f (z-d) := by
      funext x
      rw [heat_apply,Real.coe_toNNReal _ (sub_nonneg.mpr hz.le)]
    refine (hw.congr_deriv ?_).congr_of_eventuallyEq ?_
    · exact congrArg (fun k : ℝ → ℝ => (1/2:ℝ)*spacePair k φ.second) (eq q hq.1).symm
    · filter_upwards [Ioi_mem_nhds hq.1] with z hz
      exact congrArg (fun k => spacePair k φ.val) (eq z hz)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h hc.continuousOn hd
    (hc'.intervalIntegrable d r)
  rw [intervalIntegral.integral_of_le h,show g d = spacePair f φ.val by simp [g]] at he
  exact ⟨hc'.integrableOn_Icc.mono_set Ioc_subset_Icc_self,he.symm⟩

end SheTheorem.CTem
