module
public import SheTheorem.WeakExistence.CoupledTests
public import SheTheorem.WeakExistence.MixedIdentification

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw
open Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {Y : Ω → FieldPath}

variable {Ξ : Type*} [m' : MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 m'} {U : WhiteNoise Q G} {Z : Ξ → FieldPath}

open TopologicalSpace
variable {b σ : Coefficient} {f : CTem}

theorem continuous_residual (hb : Measurable b) (h : ConditionH b σ)
    (f : CTem) (ψ : SmoothTest) (T : ℝ≥0) : Continuous (residual b f ψ T) := by
  obtain ⟨_,h⟩ := h
  apply continuous_iff_seqContinuous.mpr
  intro p v hp
  exact (pair_path_limit hp ψ T).sub ((drift_path_limit h hb hp ψ T).const_add _)

theorem continuous_pair (p : FieldPath) (ψ : SmoothTest) :
    Continuous (fun t => spacePair (p t) ψ.val) := by
  apply continuous_iff_seqContinuous.mpr
  intro a t ha
  have hc : Continuous (fun s => ContinuousMap.const ℝ≥0 (p s)) :=
    ContinuousMap.continuous_const'.comp p.continuous
  exact pair_path_limit ((hc.tendsto _).comp ha) ψ 0

variable [F.IsRightContinuous] [G.IsRightContinuous] [F.IsComplete P] [G.IsComplete Q]

/-- Restore the all-times quantifier separately for each test. -/
theorem weak_of_fixed (hb : Measurable b) (hs : Measurable σ) (h : ConditionH b σ)
    (hy : PredictableField F (readPath Y)) (h0 : ∀ᵐ ω ∂P, Y ω 0 = f)
    (he : ∀ ψ T, (fun ω => residual b f ψ T (Y ω)) =ᵐ[P]
      localIntegral W (hy.testedDiffusion hs ψ)
        (testedDiffusion_localL2 h (path_tempered P Y) ψ) T) :
    WeakSolution W b σ f (readPath Y) := by
  refine WeakSolution.of_conditionH W ⟨hb,hs⟩ h hy (path_tempered P Y)
    (h0.mono fun ω hw x => by simp [readPath,hw]) ?_
  intro ψ
  have hd := TestDomain.of_conditionH ⟨hb,hs⟩ h hy (path_tempered P Y) f ψ
  filter_upwards [hd.deterministic,ae_all_iff.mpr fun n => he ψ (denseSeq ℝ≥0 n)] with ω hu hω
  have hc : Continuous (driftIntegral b (readPath Y) ψ ω) := by
    rw [continuous_iff_continuousAt]
    intro t
    let R := t+1
    have ht : t < R := lt_add_one t
    have hi : IntegrableOn (weakDrift b (readPath Y) ψ ω) (Icc (0:ℝ) R) volume := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact (hu R).2.2.2
    have hl : Tendsto (fun a : ℝ≥0 => (a:ℝ)) (𝓝 t) (𝓝[Icc (0:ℝ) R] (t:ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨NNReal.continuous_coe.tendsto _,
        (eventually_lt_nhds ht).mono fun a ha => ⟨a.property,ha.le⟩⟩
    exact (intervalIntegral.continuousOn_primitive hi (t:ℝ) ⟨t.property,ht.le⟩).tendsto.comp hl
  let I := localIntegral W hd.predictable hd.localL2
  have hI : Continuous (fun t => I t ω) :=
    (localIntegral_spec W hd.predictable hd.localL2).1.1 ω
  have eq : (fun t => residual b f ψ t (Y ω)) = (fun t => I t ω) :=
    (denseRange_denseSeq ℝ≥0).equalizer
      ((continuous_pair (Y ω) ψ).sub (continuous_const.add hc)) hI (funext hω)
  intro t
  exact sub_eq_iff_eq_add'.mp (congrFun eq t)

theorem Copy.weak (c : Copy W Y U Z) (hb : Measurable b) (hs : Measurable σ)
    (h : ConditionH b σ) (hw : WeakSolution W b σ f (readPath Y)) :
    WeakSolution U b σ f (readPath Z) := by
  have my := measurable_path c.src
  have mz := measurable_path c.dst
  have h0 : ∀ᵐ u ∂Q, Z u 0 = f := by
    have hm : MeasurableSet {p : FieldPath | p 0 = f} :=
      (isClosed_eq (continuous_eval_const 0) continuous_const).measurableSet
    apply (ae_map_iff mz.aemeasurable hm).mp
    rw [← c.paths]
    exact (ae_map_iff my.aemeasurable hm).mpr (hw.initial.mono fun ω hω => CTem.ext hω)
  apply weak_of_fixed hb hs h c.dst h0
  intro ψ T
  have hi := c.test_law hs h ψ T
  have hm : MeasurableSet {z : FieldPath × ℝ | residual b f ψ T z.1 = z.2} :=
    measurableSet_eq_fun ((continuous_residual hb h f ψ T).measurable.comp measurable_fst) measurable_snd
  have h₁ := (localIntegral_spec W (c.src.testedDiffusion hs ψ)
    (testedDiffusion_localL2 h (path_tempered P Y) ψ)).2.2.1 T
  have h₂ := (localIntegral_spec U (c.dst.testedDiffusion hs ψ)
    (testedDiffusion_localL2 h (path_tempered Q Z) ψ)).2.2.1 T
  apply (ae_map_iff (mz.prodMk (h₂.measurable.mono (G.le T) le_rfl)).aemeasurable hm).mp
  rw [← hi]
  apply (ae_map_iff (my.prodMk (h₁.measurable.mono (F.le T) le_rfl)).aemeasurable hm).mpr
  exact (hw.equation ψ).mono fun ω hω => sub_eq_iff_eq_add'.mpr (hω T)

end SheTheorem.JointLaw
