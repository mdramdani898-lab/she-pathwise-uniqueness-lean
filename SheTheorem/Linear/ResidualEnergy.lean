module
public import SheTheorem.Linear.ResidualScale

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear
open WeightedConvolution
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {A D : SolutionField Ω} {a γ : ℝ} {T : ℝ≥0}

namespace Residual

def rem (A D : SolutionField Ω) (h : PositiveExponent) : SolutionField Ω :=
  fun q ω x => A q ω x - ratio (radius h) (A q ω x) (D q ω x) * D q ω x

theorem pred (ha : PredictableField F A) (hd : PredictableField F D) (h : PositiveExponent) :
    PredictableField F (rem A D h) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact Measurable.sub ha (((clipped ha hd h 0 0).pred).mul hd)

def energy (P : Measure Ω) (a : ℝ) (A : SolutionField Ω) (q : ℝ) :=
  ∫ p, (A q.toNNReal p.1 p.2)^2 ∂P.prod (spatialMeasure a)

theorem energy_nn (P : Measure Ω) (a : ℝ) (A : SolutionField Ω) (q : ℝ) :
    0 ≤ energy P a A q := integral_nonneg fun _ => sq_nonneg _

theorem energy_meas (P : Measure Ω) [IsProbabilityMeasure P] (a : ℝ)
    (ha : PredictableField F A) : Measurable (energy P a A) := by
  have hm : Measurable (fun p : ℝ × Ω × ℝ => A p.1.toNNReal p.2.1 p.2.2) :=
    (measurable_field ha).comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  exact (hm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

omit [IsProbabilityMeasure P] in
theorem moment_eq (ha : PredictableField F A) {q : ℝ}
    (hi : Integrable (fun p : Ω × ℝ => (A q.toNNReal p.1 p.2)^2) (P.prod (spatialMeasure a))) :
    moment P A a q = ENNReal.ofReal (energy P a A q) := by
  have hm := Ito.at_m ha q.toNNReal
  unfold energy moment
  erw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _),
    lintegral_prod _ (hm.pow_const 2).ennreal_ofReal.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [] with ω
  have hm' : Measurable (A q.toNNReal ω) := hm.comp (measurable_const (a := ω) |>.prodMk measurable_id)
  erw [spatialMeasure,lintegral_withDensity_eq_lintegral_mul _
    (continuous_stabilityWeight a).measurable.ennreal_ofReal (hm'.pow_const 2).ennreal_ofReal]
  rfl

/-- Time-uniform majorization and vanishing normalized time integral. -/
structure Bounds (P : Measure Ω) (a γ : ℝ) (T : ℝ≥0) (R : PositiveExponent → SolutionField Ω)
    (B : ℝ) : Prop where
  nn : 0 ≤ B
  moment : ∀ h (q : ℝ), q.toNNReal ≤ T →
    WeightedConvolution.moment P (R h) a q = ENNReal.ofReal (energy P a (R h) q)
  bound : ∀ h (q : ℝ), q.toNNReal ≤ T → energy P a (R h) q ≤ B * scale γ h
  limit : ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {h : ι → PositiveExponent},
    Tendsto (fun i => (h i).val) l (𝓝 0) →
    Tendsto (fun i => (∫ q in Ioc (0:ℝ) T, energy P a (R (h i)) q) / scale γ (h i)) l (𝓝 0)

theorem bounds (hA : PredictableField F A) (hD : PredictableField F D)
    (hg : γ ∈ Icc (3/4:ℝ) 1) {J B : ℝ → ℝ}
    (hi : Integrable (fun x => (16 * J x^4 * B x)^2) (spatialMeasure a))
    (hh : ∀ q ≤ T, ∀ᵐ ω ∂P, ∀ x,
      0 ≤ J x ∧ 1 ≤ B x ∧ |A q ω x| ≤ B x ∧ |A q ω x| ≤ J x * |D q ω x| ^ γ) :
    ∃ M, Bounds P a γ T (rem A D) M := by
  let μ := P.prod (spatialMeasure a)
  let b (p : Ω × ℝ) := (16 * J p.2^4 * B p.2)^2
  have ib : Integrable b μ := hi.comp_snd P
  let M := ∫ p, b p ∂μ
  have hM : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  let g (h : PositiveExponent) (q : ℝ) (p : Ω × ℝ) :=
    (rem A D h q.toNNReal p.1 p.2)^2 / scale γ h
  have hm (h q) : Measurable (g h q) :=
    ((Ito.at_m (pred hA hD h) q.toNNReal).pow_const 2).div_const _
  have hd (h : PositiveExponent) (q : ℝ) (hq : q.toNNReal ≤ T) :
      ∀ᵐ p ∂μ, ‖g h q p‖ ≤ b p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hh _ hq)] with p hp
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hp p.2
    rw [Real.norm_of_nonneg (show 0 ≤ g h q p from div_nonneg (sq_nonneg _) (scale_pos _ _).le)]
    exact clip_bound hg h₁ h₂ h₃ h₄ h
  have ih (h) (q : ℝ) (hq : q.toNNReal ≤ T) := ib.mono' (hm h q).aestronglyMeasurable (hd h q hq)
  have hu (h) (q : ℝ) (hq : q.toNNReal ≤ T) : energy P a (rem A D h) q / scale γ h ≤ M := by
    rw [energy,← integral_div]
    exact integral_mono_ae (ih h q hq) ib ((hd h q hq).mono fun _ h => (le_abs_self _).trans h)
  refine ⟨M,hM,?_,fun h q hq => (div_le_iff₀ (scale_pos γ h)).mp (hu h q hq),?_⟩
  · intro h q hq
    apply moment_eq (pred hA hD h)
    simpa only [g,div_mul_cancel₀ _ (scale_pos γ h).ne'] using
      (ih h q hq).mul_const (scale γ h)
  intro ι l _ h ht
  simp_rw [← integral_div]
  conv_rhs => rw [← integral_zero ℝ ℝ (μ := volume.restrict (Ioc (0:ℝ) T))]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · filter_upwards [] with i
    exact ((energy_meas P a (pred hA hD (h i))).div_const _).aestronglyMeasurable
  · filter_upwards [] with i
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    rw [Real.norm_of_nonneg (div_nonneg (energy_nn _ _ _ _) (scale_pos _ _).le)]
    exact hu _ _ (Real.toNNReal_le_iff_le_coe.mpr hq.2)
  · exact integrable_const _
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
  have hq' := Real.toNNReal_le_iff_le_coe.mpr hq.2
  simp_rw [energy,← integral_div]
  conv_rhs => rw [← integral_zero (Ω × ℝ) ℝ (μ := μ)]
  refine tendsto_integral_filter_of_dominated_convergence b
    (Eventually.of_forall fun i => (hm (h i) q).aestronglyMeasurable)
    (Eventually.of_forall fun i => hd (h i) q hq') ib ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hh _ hq')] with p hp
  have hzero : D q.toNNReal p.1 p.2 = 0 → A q.toNNReal p.1 p.2 = 0 := by
    intro hz
    have h₁ := (hp p.2).2.2.2
    rw [hz,abs_zero,Real.zero_rpow (by linarith [hg.1] : γ ≠ 0),mul_zero] at h₁
    exact abs_nonpos_iff.mp h₁
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_exact ht _ _ hzero] with i he
  simp only [rem,he,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div]

end Residual
end SheTheorem.Linear
