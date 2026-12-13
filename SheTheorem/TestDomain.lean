module

public import SheTheorem.Solution

@[expose] public section
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 m}
variable {u : SolutionField Ω} {b σ : Coefficient}

theorem SmoothTest.second_continuous (φ : SmoothTest) : Continuous φ.second :=
  (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp φ.smooth).2).2.continuous

theorem PredictableField.testedDiffusion (hu : PredictableField F u) (hs : Measurable σ)
    (φ : SmoothTest) : PredictableField F (SheTheorem.testedDiffusion σ u φ) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : ℝ≥0 × Ω => p.1) := by
    apply measurable_of_Ioi
    intro s
    convert measurableSet_predictable_Ioi_prod (𝓕 := F) (i := s) MeasurableSet.univ using 1
    ext p
    simp
  exact (φ.smooth.continuous.measurable.comp measurable_snd).mul
    (hs.comp ((ht.comp measurable_fst).prodMk (measurable_snd.prodMk hu)))

/-- Joint evaluation is continuous for a path in the weighted topology. -/
theorem CTem.continuous_path_eval {v : ℝ≥0 → CTem} (hv : Continuous v) :
    Continuous (fun p : ℝ≥0 × ℝ => v p.1 p.2) := by
  let μ : PositiveExponent := ⟨1,zero_lt_one⟩
  have hw := ((continuous_iff_weighted.mp hv μ).comp
    (continuous_fst (X := ℝ≥0) (Y := ℝ))).eval continuous_snd
  have hd : Continuous (fun p : ℝ≥0 × ℝ => temWeight μ p.2) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_snd.abs)
  convert hw.div hd (fun _ => Real.exp_ne_zero _) using 1
  funext p
  simp only [Function.comp_apply,weighted_apply]
  exact (mul_div_cancel_left₀ _ (Real.exp_ne_zero _)).symm

private theorem path_bound {v : ℝ≥0 → CTem} (hv : Continuous v)
    (T : ℝ≥0) {ψ : ℝ → ℝ} (hk : HasCompactSupport ψ) :
    ∃ B : ℝ, ∀ t ≤ T, ∀ x ∈ tsupport ψ, |v t x| ≤ B := by
  have hK := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).prod hk.isCompact
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (CTem.continuous_path_eval hv).continuousOn
  exact ⟨B,fun t ht x hx => by simpa using hB (t,x) ⟨⟨bot_le,ht⟩,hx⟩⟩

private theorem pairing_domain {g : ℝ≥0 → ℝ → ℝ} {ψ : ℝ → ℝ}
    (hm : Measurable (fun p : ℝ≥0 × ℝ => g p.1 p.2)) (hc : Continuous ψ)
    (hk : HasCompactSupport ψ) (T : ℝ≥0)
    (hb : ∃ B : ℝ, ∀ t ≤ T, ∀ x ∈ tsupport ψ, |g t x| ≤ B) :
    Integrable (fun x => g T x * ψ x) volume ∧
    IntegrableOn (fun s : ℝ => spacePair (g s.toNNReal) ψ) (Ioc (0 : ℝ) T) volume := by
  obtain ⟨B,hB⟩ := hb
  have hi := (hc.integrable_of_hasCompactSupport (μ := volume) hk).norm.const_mul B
  have hbound (t) (ht : t ≤ T) (x) : ‖g t x * ψ x‖ ≤ B * ‖ψ x‖ := by
    by_cases hx : x ∈ tsupport ψ
    · rw [norm_mul, Real.norm_eq_abs (g t x)]
      exact mul_le_mul_of_nonneg_right (hB t ht x hx) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hm' : Measurable (fun p : ℝ × ℝ => g p.1.toNNReal p.2 * ψ p.2) :=
    (hm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)).mul
      (hc.measurable.comp measurable_snd)
  refine ⟨hi.mono' (((hm.comp (measurable_const.prodMk measurable_id)).mul
    hc.measurable).aestronglyMeasurable) (ae_of_all _ (hbound T le_rfl)),?_⟩
  apply IntegrableOn.of_bound measure_Ioc_lt_top
    hm'.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (∫ x, B * ‖ψ x‖)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact norm_integral_le_of_norm_le hi (ae_of_all _ (hbound s.toNNReal
    (Real.toNNReal_le_iff_le_coe.mpr hs.2)))

private theorem growth_on_support (hH : ConditionH b σ) {v : ℝ≥0 → CTem} (hv : Continuous v)
    (T : ℝ≥0) (φ : SmoothTest) : ∃ D : ℝ, ∀ t ≤ T, ∀ x ∈ tsupport φ.val,
      |b (t,x,v t x)| ≤ D ∧ |σ (t,x,v t x)| ≤ D := by
  obtain ⟨γ,_,hT⟩ := hH
  obtain ⟨C,L,K,a,r,hb⟩ := hT T
  obtain ⟨B,hB⟩ := path_bound hv T φ.compact
  refine ⟨C * (1 + B), fun t ht x hx => ?_⟩
  have he := (hb.growth t ht x (v t x)).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (hB t ht x hx) 1) C.coe_nonneg)
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans he,
    (le_add_of_nonneg_left (abs_nonneg _)).trans he⟩

theorem testedDiffusion_localL2 (hH : ConditionH b σ) (hp : TemperedPaths P u) (φ : SmoothTest) :
    LocallySquareIntegrable P (testedDiffusion σ u φ) := by
  intro T
  filter_upwards [hp] with ω hω
  obtain ⟨v,hv,he⟩ := hω
  obtain ⟨D,hD⟩ := growth_on_support hH hv T φ
  let g (x : ℝ) := φ x * D
  have hg : Continuous g := φ.smooth.continuous.mul continuous_const
  have hk : HasCompactSupport g := φ.compact.mul_right (f' := fun _ => D)
  have hi : Integrable (fun x => g x ^ 2) volume := by
    simp only [sq]
    exact (hg.mul hg).integrable_of_hasCompactSupport (hk.mul_left (f := g))
  let B := ∫⁻ x : ℝ, ‖g x ^ 2‖ₑ
  have hB : B ≠ ∞ := (hasFiniteIntegral_iff_eNorm.mp hi.hasFiniteIntegral).ne
  apply ne_top_of_le_ne_top (b := ∫⁻ _s in Ioc (0 : ℝ) (T : ℝ), B)
  · rw [setLIntegral_const]
    exact ENNReal.mul_ne_top hB measure_Ioc_lt_top.ne
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  apply lintegral_mono
  intro x
  dsimp only
  rw [Real.eNorm_eq_ofReal (sq_nonneg _),Real.eNorm_eq_ofReal (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply sq_le_sq.mpr
  simp only [testedDiffusion,he,g,abs_mul]
  by_cases hx : x ∈ tsupport φ.val
  · exact mul_le_mul_of_nonneg_left
      ((hD s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) x hx).2.trans (le_abs_self _))
      (abs_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- Under the manuscript's hypotheses the domain proofs impose no extra moment,
regularity or boundedness conditions on the solution field. -/
theorem TestDomain.of_conditionH (hB : BorelCoefficients b σ) (hH : ConditionH b σ)
    (hu : PredictableField F u) (hp : TemperedPaths P u) (f : CTem) (φ : SmoothTest) :
    TestDomain P F b σ f u φ := by
  refine ⟨hu.testedDiffusion hB.2 φ,testedDiffusion_localL2 hH hp φ,?_,?_⟩
  · exact (f.toContinuousMap.continuous.mul φ.smooth.continuous).integrable_of_hasCompactSupport
      (φ.compact.mul_left (f := fun x => f x))
  filter_upwards [hp] with ω hω T
  obtain ⟨v,hv,he⟩ := hω
  have hm : Measurable (fun p : ℝ≥0 × ℝ => u p.1 ω p.2) := by
    simp only [he]
    exact (CTem.continuous_path_eval hv).measurable
  have hb : Measurable (fun p : ℝ≥0 × ℝ => driftSlice b u p.1 ω p.2) :=
    hB.1.comp (measurable_fst.prodMk (measurable_snd.prodMk hm))
  have huB {ψ : ℝ → ℝ} (hk : HasCompactSupport ψ) :
      ∃ B : ℝ, ∀ t ≤ T, ∀ x ∈ tsupport ψ, |u t ω x| ≤ B := by
    simp only [he]
    exact path_bound hv T hk
  obtain ⟨D,hD⟩ := growth_on_support hH hv T φ
  have h₀ := pairing_domain (g := fun t => u t ω) hm φ.smooth.continuous φ.compact T
    (huB φ.compact)
  have h₂ := pairing_domain (g := fun t => u t ω) hm φ.second_continuous
    φ.compact.deriv.deriv T (huB φ.compact.deriv.deriv)
  have h₁ := pairing_domain (g := fun t => driftSlice b u t ω) hb φ.smooth.continuous
    φ.compact T ⟨D,fun t ht x hx => by simpa only [driftSlice,he] using (hD t ht x hx).1⟩
  exact ⟨h₀.1,h₂.1,h₁.1,(h₂.2.const_mul (1 / 2 : ℝ)).add h₁.2⟩

/-- A constructor for the existence branch that discharges all the test domains. -/
theorem WeakSolution.of_conditionH [IsProbabilityMeasure P] [F.IsRightContinuous]
    [F.IsComplete P] (W : WhiteNoise P F) {f : CTem}
    (hB : BorelCoefficients b σ) (hH : ConditionH b σ)
    (hu : PredictableField F u) (hp : TemperedPaths P u)
    (hi : HasInitialValue (ae P) u 0 f)
    (he : ∀ φ : SmoothTest, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      spacePair (u t ω) φ.val = spacePair f φ.val + driftIntegral b u φ ω t +
        localIntegral W (hu.testedDiffusion hB.2 φ) (testedDiffusion_localL2 hH hp φ) t ω) :
    WeakSolution W b σ f u :=
  ⟨hu,hp,hi,TestDomain.of_conditionH hB hH hu hp f,he⟩

/-- Recover indistinguishability from equality of the spatial slices at dense
times. This works directly with fields that have exceptional samples. -/
theorem TemperedPaths.agree_of_dense_times {v : SolutionField Ω} {ι : Type*} [Countable ι]
    (hu : TemperedPaths P u) (hv : TemperedPaths P v)
    (times : ι → ℝ≥0) (hd : DenseRange times)
    (he : ∀ i, ∀ᵐ ω ∂P, u (times i) ω = v (times i) ω) : PathsAgree (ae P) u v := by
  filter_upwards [hu,hv,ae_all_iff.mpr he] with ω h₁ h₂ hω t x
  obtain ⟨a,ha,ha'⟩ := h₁
  obtain ⟨c,hc,hc'⟩ := h₂
  have heq : a = c := hd.equalizer ha hc (funext fun i => CTem.ext fun y =>
    (ha' _ y).symm.trans ((congrFun (hω i) y).trans (hc' _ y)))
  rw [ha',hc',heq]

end SheTheorem
