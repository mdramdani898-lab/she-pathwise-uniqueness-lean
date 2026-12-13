module
public import SheTheorem.RestartClosure
public import SheTheorem.StoppedWeakEquation

@[expose] public section
open MeasureTheory Set Filter Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.WeightedConvolution
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {u : SolutionField Ω} {T : ℝ≥0} {n : ℝ}
    {b σ : Coefficient} {τ : Ω → WithTop ℝ≥0}

private theorem norm_bound {G : SolutionField Ω} (hp : PredictableField F G)
    (q : ℝ≥0) (x : ℝ) {D : ℝ} (hd : 0 ≤ D) (h : ∀ᵐ ω ∂P, |G q ω x| ≤ D) :
    ∃ hg : MemLp (fun ω => G q ω x) 2 P, ‖hg.toLp _‖ ≤ D := by
  have hm : Measurable (fun ω => G q ω x) :=
    (measurable_field hp).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have hi : MemLp (fun ω => G q ω x) 2 P :=
    MemLp.of_bound hm.aestronglyMeasurable D (by simpa only [Real.norm_eq_abs] using h)
  refine ⟨hi,?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) hd).mp
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  have ht := (memLp_two_iff_integrable_sq (Lp.memLp (hi.toLp _)).aestronglyMeasurable).mp
    (Lp.memLp (hi.toLp _))
  have he : (∫ _ : Ω, D^2 ∂P) = D^2 := by simp
  apply le_trans _ he.le
  simp only [Real.inner_apply,← sq]
  apply integral_mono_ae ht (integrable_const _)
  filter_upwards [h,hi.coeFn_toLp] with ω hw he'
  rw [he',← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hw 2

/-- Both stopped sources of Lemma 2.4 meet the joint envelope of Lemma 2.7.
No moment hypothesis on the unstopped solution is needed. -/
theorem stopped_envelope (hu : PredictableField F u) (hτ : IsStoppingTime F τ)
    (hm : BorelCoefficients b σ) (hH : ConditionH b σ)
    (κ : PositiveExponent) (hn : 0 ≤ n)
    (hloc : ∀ᵐ ω ∂P, ∀ q ≤ T, (q : WithTop ℝ≥0) ≤ τ ω →
      ∀ y, temWeight κ y * |u q ω y| ≤ n) :
    ∃ M : ℝ, 0 ≤ M ∧ RestartEnvelope P (stopField τ (driftSlice b u))
      (stoppedDiffusion τ σ u) T M κ.val := by
  obtain ⟨_,_,hg⟩ := hH
  obtain ⟨C,L,K,a,d,hc⟩ := hg T
  let D := (C:ℝ) * (1+n)
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨D+D,add_nonneg hd hd,?_⟩
  intro q hq x
  let E := exp (κ.val * |x|)
  have hp : 0 < E := exp_pos _
  have h1 : 1 ≤ E := one_le_exp_iff.mpr (mul_nonneg κ.property.le (abs_nonneg _))
  have he : ∀ᵐ ω ∂P, |stoppedDiffusion τ b u q ω x| +
      |stoppedDiffusion τ σ u q ω x| ≤ D * E := by
    filter_upwards [hloc] with ω hw
    unfold stoppedDiffusion stopField
    split_ifs with ht
    · have hval := hw q hq ht.2 x
      unfold temWeight at hval
      rw [neg_mul,exp_neg,inv_mul_eq_div] at hval
      have hz : |u q ω x| ≤ n*E := (div_le_iff₀ hp).mp hval
      apply (hc.growth q hq x (u q ω x)).trans
      unfold D
      rw [mul_assoc,add_mul,one_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add h1 hz) C.property
    · simpa only [abs_zero,add_zero] using mul_nonneg hd hp.le
  obtain ⟨hb,hb'⟩ := norm_bound (hu.stoppedDiffusion hτ hm.1) q x
    (mul_nonneg hd hp.le) (he.mono fun _ h => (le_add_of_nonneg_right (abs_nonneg _)).trans h)
  obtain ⟨hs,hs'⟩ := norm_bound (hu.stoppedDiffusion hτ hm.2) q x
    (mul_nonneg hd hp.le) (he.mono fun _ h => (le_add_of_nonneg_left (abs_nonneg _)).trans h)
  refine ⟨hb,hs,?_⟩
  rw [add_mul]
  exact add_le_add hb' hs'

end SheTheorem.WeightedConvolution
