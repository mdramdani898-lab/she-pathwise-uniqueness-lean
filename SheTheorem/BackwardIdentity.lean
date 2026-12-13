module
public import SheTheorem.BackwardDrift

@[expose] public section
open Topology Filter MeasureTheory Set Real
open scoped NNReal
noncomputable section
namespace SheTheorem
open Backward
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {S : ℝ≥0}
    {u : SolutionField Ω} {τ : Ω → WithTop ℝ≥0} {b σ : Coefficient} {f : CTem}
    [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}

/-- Weak-to-mild dual identity, after removing the cutoff. The terminal
time T can precede or follow the deterministic bound S on the stop.
For each T and φ separately the equality holds almost surely. -/
theorem WeakSolution.heatContinuation_backward (hu : WeakSolution W b σ f u)
    (hτ : IsStoppingTime F τ) (ht : ∀ᵐ ω ∂P, τ ω ≤ ↑S) (hB : BorelCoefficients b σ)
    (hH : ConditionH b σ) {n : ℝ} (κ : PositiveExponent)
    (hloc : ∀ᵐ ω ∂P, ∀ q ≤ S, (q : WithTop ℝ≥0) ≤ τ ω →
      ∀ y, temWeight κ y * |u q ω y| ≤ n) (T : ℝ≥0) (φ : SmoothTest) :
    ∃ hi : MemLp (zeroExtendField (source φ T (stoppedDiffusion τ σ u))) 2
        (volume.prod (P.prod volume)),
      Integrable (fun x => f x * φ.flow T x) ∧
      ∀ᵐ ω ∂P, IntegrableOn (drift φ T (stopField τ (driftSlice b u)) ω) (Ioc (0:ℝ) T) ∧
        spacePair (heatContinuation τ u T ω) φ.val =
          spacePair f (φ.flow T) +
          (∫ q in Ioc (0:ℝ) T, drift φ T (stopField τ (driftSlice b u)) ω q) +
          integralUpTo W (Backward.predictable (hu.predictable.stoppedDiffusion hτ hB.2) φ T) hi T ω := by
  have hp := hu.predictable.stoppedDiffusion hτ hB.2
  obtain ⟨⟨A,hG⟩,hg⟩ := stopped_growth (P := P) (T := T) (τ := τ) (u := u) (n := n) hH κ (by
    filter_upwards [hloc,ht] with ω hw hs q _ hq
    exact hw _ (WithTop.coe_le_coe.mp (hq.trans hs)) hq)
  have hi := source_memLp φ hp hg
  choose hk htest using fun k => hu.heatContinuation_moving hτ ht hB hH κ hloc (tests φ T k)
  obtain ⟨j,hj,hL⟩ := (tendstoInMeasure_of_tendsto_Lp
    (noise_limit W hp φ hi hk)).exists_seq_tendsto_ae
  have h₀ := pair_cut (κ := κ) φ f.toContinuousMap.continuous.measurable (f.exponential_bound κ) T
  refine ⟨hi,h₀.1,?_⟩
  filter_upwards [hG,hL,ae_all_iff.mpr htest,(hu.heatContinuation_regular hτ).2.2.1]
    with ω hA hz hcut hpath
  obtain ⟨v,hv,he⟩ := hpath
  have hm (t) : Measurable (stopField τ (driftSlice b u) t ω) :=
    (WeightedConvolution.measurable_field (hu.predictable.stoppedDiffusion hτ hB.1)).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  obtain ⟨hI,hD⟩ := drift_limit φ T ω κ hA hm hv he (fun k => (hcut k).1)
  refine ⟨hI,?_⟩
  have hEnd : Tendsto (fun k => spacePair (heatContinuation τ u T ω)
      ((tests φ T k).slice T).val) atTop (𝓝 (spacePair (heatContinuation τ u T ω) φ.val)) := by
    rw [show heatContinuation τ u T ω = (v T).toContinuousMap from funext (he _)]
    have h := (pair_cut (κ := κ) φ (v T).toContinuousMap.continuous.measurable
      ((v T).exponential_bound κ) 0).2
    simpa only [tests,SmoothTest.backward,SmoothTest.truncated,sub_self,NNReal.coe_zero,
      show φ.flow 0 = φ.val from funext φ.flow_zero] using h
  have hStart : Tendsto (fun k => spacePair f ((tests φ T k).slice 0).val)
      atTop (𝓝 (spacePair f (φ.flow T))) := by
    simpa only [tests,SmoothTest.backward,SmoothTest.truncated,sub_zero] using h₀.2
  exact tendsto_nhds_unique ((hEnd.comp hj.tendsto_atTop).congr (fun k => (hcut (j k)).2))
    (((hStart.add hD).comp hj.tendsto_atTop).add hz)

end SheTheorem
