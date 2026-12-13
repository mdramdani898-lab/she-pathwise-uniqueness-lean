module
public import SheTheorem.HeatContinuation

@[expose] public section
open Topology Filter MeasureTheory Set Real
open scoped NNReal
noncomputable section
namespace SheTheorem.CTem
variable {t : ℝ} {ψ : ℝ → ℝ}

theorem continuous_pair_heat (f : CTem) (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
    Continuous (fun t : ℝ≥0 => spacePair (heat t f) ψ) := by
  let g := fun t x => heat t f x * ψ x
  have hg : Continuous (Function.uncurry g) :=
    (continuous_path_eval (continuous_heat_path f)).mul (hc.comp continuous_snd)
  have he (t : ℝ≥0) : spacePair (heat t f) ψ = ∫ x in tsupport ψ, g t x := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)).symm
    simp [image_eq_zero_of_notMem_tsupport hx]
  simp_rw [he]
  exact continuous_parametric_integral_of_continuous hg hk.isCompact

private def absInput (f : CTem) : CTem where
  toContinuousMap := ⟨fun x => |f x|,f.toContinuousMap.continuous.abs⟩
  bounded μ := by simpa using f.bounded μ

private theorem continuous_average (f : CTem) (ht : 0 < t) :
    Continuous (heatAverage f t) :=
  (heat ⟨t,ht.le⟩ f).toContinuousMap.continuous

/-- Absolute Fubini for a tempered datum paired with a compact test. -/
theorem integrable_pair_kernel (f : CTem) (ht : 0 < t)
    (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
    Integrable (fun z : ℝ × ℝ => heatKernel t (z.1-z.2) * f z.2 * ψ z.1)
      (volume.prod volume) := by
  have hm : Continuous (fun z : ℝ × ℝ => heatKernel t (z.1-z.2) * f z.2 * ψ z.1) :=
    (((continuous_heatKernel ht).comp (continuous_fst.sub continuous_snd)).mul
      (f.toContinuousMap.continuous.comp continuous_snd)).mul (hc.comp continuous_fst)
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun x => (f.integrable_heatKernel ht x).mul_const (ψ x),?_⟩
  have hi := ((continuous_average (absInput f) ht).mul hc.abs).integrable_of_hasCompactSupport
    (μ := volume) (hk.abs.mul_left (f := heatAverage (absInput f) t))
  apply hi.congr
  filter_upwards [] with x
  rw [Pi.mul_apply,heatAverage_eq_sub _ ht,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (heatKernel_pos ht _)]
  rfl

theorem pair_kernel_eq (f : CTem) (ht : 0 < t)
    (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
    spacePair (heatAverage f t) ψ =
      ∫ z, heatKernel t (z.1-z.2) * f z.2 * ψ z.1 ∂(volume.prod volume) := by
  rw [integral_prod _ (f.integrable_pair_kernel ht hc hk),spacePair]
  simp only [heatAverage_eq_sub _ ht,integral_mul_const]

/-- A wider Gaussian absorbs the quadratic factor in the time derivative.
The constant is local in t and independent of the space variable. -/
theorem envelope_gaussian (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, kernelEnvelope t z ≤ C * heatKernel (4*t) z := by
  let A := 8*t / (t/2)^2 + 1/(t/2)
  let B := (√(2*π*(t/2)))⁻¹
  let D := √(2*π*(4*t))
  have hd : 0 < D := by unfold D; positivity
  have hb : 0 < B := by unfold B; positivity
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A * B * D,by positivity,fun z => ?_⟩
  let u := z^2 / (8*t)
  have hu : 0 ≤ u := by unfold u; positivity
  have he : u ≤ exp u := by linarith [add_one_le_exp u]
  have h1 : 1 ≤ exp u := one_le_exp_iff.mpr hu
  have hz : z^2 / (t/2)^2 + 1/(t/2) ≤ A * exp u := by
    unfold A
    rw [add_mul]
    apply add_le_add
    · have hz : z^2 / (t/2)^2 = 8*t / (t/2)^2 * u := by unfold u; field_simp
      rw [hz]
      exact mul_le_mul_of_nonneg_left he (by positivity)
    · exact le_mul_of_one_le_right (by positivity) h1
  rw [heatKernel,ite_eq_left (show 0 < 4*t by positivity),kernelEnvelope]
  change _ * (B * _) ≤ A * B * D * (D⁻¹ * _)
  refine (mul_le_mul_of_nonneg_right hz (by positivity)).trans_eq ?_
  rw [← mul_assoc (A * B * D),mul_inv_cancel_right₀ hd.ne',
    show -(z^2) / (2*(4*t)) = u + -(1/(4*t))*z^2 by unfold u; ring,exp_add]
  ring

private theorem compact_ibp {g g' k k' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g')
    (hk : ∀ x, HasDerivAt k (k' x) x) (hk' : Continuous k')
    (hc : HasCompactSupport k) (hc' : HasCompactSupport k') :
    (∫ x, g' x * k x) = -(∫ x, g x * k' x) := by
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have ck : Continuous k := continuous_iff_continuousAt.mpr fun x => (hk x).continuousAt
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := g) (u' := g') (v := k) (v' := k')
    (fun x _ => hg x) (fun x _ => hk x)
    ((cg.mul hk').integrable_of_hasCompactSupport (hc'.mul_left (f := g)))
    ((hg'.mul ck).integrable_of_hasCompactSupport (hc.mul_left (f := g')))
    ((cg.mul ck).integrable_of_hasCompactSupport (hc.mul_left (f := g)))
  rw [h,neg_neg]

theorem pair_kernel_ibp (ht : 0 < t) (φ : SmoothTest) (y : ℝ) :
    (∫ x, kernelDD t (x-y) * φ x) = ∫ x, heatKernel t (x-y) * φ.second x := by
  have h₁ (x : ℝ) : HasDerivAt (fun z => heatKernel t (z-y)) (kernelD t (x-y)) x := by
    simpa only [Function.comp_def,mul_one,kernelD] using
      (hasDerivAt_heatKernel ht (x-y)).comp x ((hasDerivAt_id' x).sub_const y)
  have h₂ (x : ℝ) : HasDerivAt (fun z => kernelD t (z-y)) (kernelDD t (x-y)) x := by
    simpa only [Function.comp_def,mul_one] using
      (hasDerivAt_kernelD ht (x-y)).comp x ((hasDerivAt_id' x).sub_const y)
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp φ.smooth
  have hφ (x : ℝ) := (hd x).hasDerivAt
  have hφ' (x : ℝ) := ((contDiff_infty_iff_deriv.mp hc).1 x).hasDerivAt
  rw [compact_ibp h₂ ((continuous_kernelDD ht).comp (continuous_id'.sub continuous_const))
    hφ hc.continuous φ.compact φ.compact.deriv,
    compact_ibp h₁ ((continuous_kernelD ht).comp (continuous_id'.sub continuous_const))
      hφ' φ.second_continuous φ.compact.deriv φ.compact.deriv.deriv,neg_neg]
  rfl

end SheTheorem.CTem
