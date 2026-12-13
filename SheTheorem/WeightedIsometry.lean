module

public import SheTheorem.SpatialL2
public import SheTheorem.JointConvolution

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.WeightedConvolution

def spatialMeasure (a : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (stabilityWeight a x))

instance (a : ℝ) : SFinite (spatialMeasure a) := by unfold spatialMeasure; infer_instance

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {B : SolutionField Ω} {s r : ℝ≥0} {a : ℝ}
    {W : WhiteNoise P F} {h : PredictableField F B} {X : (ℝ≥0 × ℝ) → Ω → ℝ}

/-- The middle term of (8) written in sample, time, space order at each x. -/
theorem energy_eq (h : PredictableField F B) (s r : ℝ≥0) (x : ℝ) :
    energy P B s r x = ∫⁻ ω, ∫⁻ q in Ioo (s:ℝ) (r:ℝ), ∫⁻ y,
      ENNReal.ofReal ((heatKernel (r-q) (x-y) * B q.toNNReal ω y)^2) ∂volume ∂volume ∂P := by
  have hm := (h.measurable_heatEnergyDensity s r x).ennreal_ofReal
  unfold energy
  rw [lintegral_prod_symm _ hm.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [] with ω
  have hm' : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (heatEnergyDensity B s r x (z,ω))) :=
    hm.comp (measurable_id.prodMk measurable_const)
  rw [Measure.volume_eq_prod ℝ ℝ,lintegral_prod _ hm'.aemeasurable,
    ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr_ae
  filter_upwards [] with q
  by_cases hq : q ∈ Ioo (s:ℝ) (r:ℝ)
  · have hp : 0 < q ∧ q < (r:ℝ) := ⟨s.property.trans_lt hq.1,hq.2⟩
    simp only [indicator_of_mem hq,heatEnergyDensity,delayedConvolutionKernel,ite_eq_left hq.1,
      convolutionKernel,ite_eq_left hp]
  · rw [indicator_of_notMem hq]
    by_cases hs : (s:ℝ) < q
    · have hr : ¬ q < (r:ℝ) := fun hr => hq ⟨hs,hr⟩
      simp [heatEnergyDensity,delayedConvolutionKernel,convolutionKernel,hr]
    · simp [heatEnergyDensity,delayedConvolutionKernel,hs]

theorem IsVersion.scalar (hv : IsVersion W h s X) (x : ℝ) (hd : HeatDomain P B s r x) :
    (∫⁻ ω, ENNReal.ofReal (X (r,x) ω ^ 2) ∂P) = energy P B s r x := by
  let Z := stochasticConvolution W h hd
  have hi := (memLp_two_iff_integrable_sq (Lp.memLp Z).aestronglyMeasurable).mp (Lp.memLp Z)
  have hz : (∫ ω, Z ω ^ 2 ∂P) = ‖Z‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp [sq]
  have he : (∫⁻ ω, ENNReal.ofReal (X (r,x) ω ^ 2) ∂P) =
      ∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hv.agrees r x hd] with ω hw
    rw [hw]
  rw [he,← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _),hz,
    norm_sq_stochasticConvolution W h hd]
  exact ofReal_integral_eq_lintegral_ofReal hd (Eventually.of_forall fun _ => sq_nonneg _)

theorem IsVersion.output_measurable (hv : IsVersion W h s X) (r : ℝ≥0) :
    Measurable (fun z : Ω × ℝ => X (r,z.2) z.1) :=
  hv.measurable.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)

theorem IsVersion.output_eq (hv : IsVersion W h s X) (ha : 0 ≤ a)
    (hi : FiniteInput P B s r a) :
    (∫⁻ ω, ∫⁻ x, ENNReal.ofReal (X (r,x) ω ^ 2) ∂spatialMeasure a ∂P) =
      integrated P B s r a := by
  have hm := ((hv.output_measurable r).pow_const 2).ennreal_ofReal
  rw [lintegral_lintegral_swap (f := fun ω x => ENNReal.ofReal (X (r,x) ω ^ 2))
    hm.aemeasurable]
  have hm' : Measurable (fun x => ∫⁻ ω, ENNReal.ofReal (X (r,x) ω ^ 2) ∂P) :=
    hm.lintegral_prod_left'
  rw [spatialMeasure,lintegral_withDensity_eq_lintegral_mul _
    (continuous_stabilityWeight a).measurable.ennreal_ofReal hm']
  apply lintegral_congr_ae
  filter_upwards [ae_domain h ha hi] with x hx
  rw [Pi.mul_apply,hv.scalar x hx]

/-- Lemma 2.6. The same jointly measurable X works for every terminal time
and every admissible weight. The spatial L² class is identified P-a.s. -/
theorem IsVersion.weighted_isometry (hv : IsVersion W h s X) (ha : 0 ≤ a)
    (hi : FiniteInput P B s r a) :
    ∃ Y : Ω → Lp ℝ 2 (spatialMeasure a), MemLp Y 2 P ∧
      (∀ᵐ ω ∂P, (Y ω : ℝ → ℝ) =ᵐ[spatialMeasure a] (fun x => X (r,x) ω)) ∧
      ENNReal.ofReal (∫ ω, ‖Y ω‖^2 ∂P) = integrated P B s r a ∧
      integrated P B s r a ≤ cost P B s r a a ∧ cost P B s r a a < ∞ := by
  have hb := integrated_le (P := P) h ha s r
  have hf := cost_finite hi
  have he := hv.output_eq ha hi
  obtain ⟨Y,hY,hy,hn⟩ := spatialL2 (f := fun ω x => X (r,x) ω) (ν := spatialMeasure a)
    (P := P) (hv.output_measurable r) (he.trans_ne (ne_top_of_le_ne_top hf hb))
  exact ⟨Y,hY,hy,hn.trans he,hb,lt_top_iff_ne_top.mpr hf⟩

/-- Uniqueness at each fixed terminal time, independent of both the scalar
representative and the choice of the spatial random variable. -/
theorem IsVersion.unique_spatial {X' : (ℝ≥0 × ℝ) → Ω → ℝ}
    (hv : IsVersion W h s X) (hv' : IsVersion W h s X') (ha : 0 ≤ a)
    (hi : FiniteInput P B s r a) {Y Y' : Ω → Lp ℝ 2 (spatialMeasure a)}
    (hy : ∀ᵐ ω ∂P, (Y ω : ℝ → ℝ) =ᵐ[spatialMeasure a] (fun x => X (r,x) ω))
    (hy' : ∀ᵐ ω ∂P, (Y' ω : ℝ → ℝ) =ᵐ[spatialMeasure a] (fun x => X' (r,x) ω)) :
    Y =ᵐ[P] Y' := by
  have hd : ∀ᵐ x ∂spatialMeasure a, HeatDomain P B s r x :=
    (withDensity_absolutelyContinuous volume _).ae_le (ae_domain h ha hi)
  have he : ∀ᵐ ω ∂P, ∀ᵐ x ∂spatialMeasure a, X (r,x) ω = X' (r,x) ω := by
    apply (Measure.ae_ae_comm (p := fun ω x => X (r,x) ω = X' (r,x) ω)
      (measurableSet_eq_fun (hv.output_measurable r) (hv'.output_measurable r))).mpr
    filter_upwards [hd] with x hx
    exact (hv.agrees r x hx).trans (hv'.agrees r x hx).symm
  filter_upwards [hy,hy',he] with ω h₁ h₂ h₃
  exact Lp.ext (h₁.trans (EventuallyEq.trans h₃ h₂.symm))

end SheTheorem.WeightedConvolution
