module
public import SheTheorem.ContinuedMild

@[expose] public section
open Topology Filter MeasureTheory Set Real
open scoped NNReal
noncomputable section
namespace SheTheorem
open WeightedConvolution
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {S : ℝ≥0}
    {u : SolutionField Ω} {τ : Ω → WithTop ℝ≥0} {b σ : Coefficient} {f : CTem}
    [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}

/-- Lemma 2.4 with the bound on the stopped process. A single jointly
measurable convolution version is selected before the time quantifier.
For each deterministic time one event works for all compact intervals. -/
theorem WeakSolution.heatContinuation_mild_version (hu : WeakSolution W b σ f u)
    (hτ : IsStoppingTime F τ) (ht : ∀ᵐ ω ∂P, τ ω ≤ ↑S) (hB : BorelCoefficients b σ)
    (hH : ConditionH b σ) {n : ℝ} (κ : PositiveExponent)
    (hbound : ∀ᵐ ω ∂P, ∀ q ≤ S, ∀ y, temWeight κ y * |stoppedProcess u τ q ω y| ≤ n) :
    ∃ V, IsVersion W (hu.predictable.stoppedDiffusion hτ hB.2) 0 V ∧
      ∀ r ≤ S, ∀ᵐ ω ∂P,
        let rhs := fun x => heatAverage f r x +
          pointDrift (stopField τ (driftSlice b u)) 0 r ω x + V (r,x) ω
        heatContinuation τ u r ω =ᵐ[volume] rhs ∧
        ∀ l d : ℝ, MemLp (heatContinuation τ u r ω) 2 (volume.restrict (Icc l d)) ∧
          MemLp rhs 2 (volume.restrict (Icc l d)) := by
  have hloc : ∀ᵐ ω ∂P, ∀ q ≤ S, (q : WithTop ℝ≥0) ≤ τ ω →
      ∀ y, temWeight κ y * |u q ω y| ≤ n := by
    filter_upwards [hbound] with ω hw q hq hs y
    simpa only [stoppedProcess_eq_of_le hs] using hw q hq y
  have hn : 0 ≤ n := by
    obtain ⟨ω,hω⟩ := hbound.exists
    exact (mul_nonneg (exp_pos _).le (abs_nonneg _)).trans (hω 0 bot_le 0)
  have hb := hu.predictable.stoppedDiffusion hτ hB.2
  obtain ⟨M,_,h⟩ := stopped_envelope hu.predictable hτ hB hH κ hn hloc
  obtain ⟨V,hV⟩ := exists_version W hb 0
  refine ⟨V,hV,?_⟩
  intro r hr
  obtain ⟨Y,hY,he⟩ := hu.heatContinuation_mild hτ ht hB hH κ hloc r
  have ha : 0 ≤ 2*κ.val + 1 := by have := κ.property; positivity
  have hd := ae_domain hb ha (h.second.2.input hb ha (lt_add_one _) bot_le hr)
  have heq : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume, Y (r,x) ω = V (r,x) ω := by
    apply (Measure.ae_ae_comm (p := fun ω x => Y (r,x) ω = V (r,x) ω)
      (measurableSet_eq_fun (hY.output_measurable r) (hV.output_measurable r))).mpr
    filter_upwards [hd] with x hx
    exact (hY.agrees _ _ hx).trans (hV.agrees _ _ hx).symm
  filter_upwards [he.exhaust,heq,(hu.heatContinuation_regular hτ).2.2.1] with ω hw hy hv
  have he' : heatContinuation τ u r ω =ᵐ[volume] fun x => heatAverage f r x +
      pointDrift (stopField τ (driftSlice b u)) 0 r ω x + V (r,x) ω := by
    filter_upwards [hw,hy] with x hx hxy
    rw [hx,hxy]
  refine ⟨he',?_⟩
  intro l d
  obtain ⟨v,_,hv⟩ := hv
  have hc : Continuous (heatContinuation τ u r ω) := by
    rw [show heatContinuation τ u r ω = (v r).toContinuousMap from funext (hv _)]
    exact (v _).toContinuousMap.continuous
  have hi : MemLp (heatContinuation τ u r ω) 2 (volume.restrict (Icc l d)) :=
    (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr (hc.pow 2).integrableOn_Icc
  exact ⟨hi,hi.ae_eq (ae_restrict_of_ae he')⟩

/-- Deterministic-time restart on the stopped continuation, now without
a mild identity as an input. The version is chosen for the starting time s. -/
theorem WeakSolution.heatContinuation_restart (hu : WeakSolution W b σ f u)
    (hτ : IsStoppingTime F τ) (ht : ∀ᵐ ω ∂P, τ ω ≤ ↑S) (hB : BorelCoefficients b σ)
    (hH : ConditionH b σ) {n : ℝ} (κ : PositiveExponent)
    (hloc : ∀ᵐ ω ∂P, ∀ q ≤ S, (q : WithTop ℝ≥0) ≤ τ ω →
      ∀ y, temWeight κ y * |u q ω y| ≤ n) (s : ℝ≥0) :
    ∃ V, IsVersion W (hu.predictable.stoppedDiffusion hτ hB.2) s V ∧
      ∀ r ∈ Icc s S, ∀ᵐ ω ∂P, heatContinuation τ u r ω =ᵐ[volume]
        (fun x => heatAverage (heatContinuation τ u s ω) (r-s : ℝ≥0) x +
          pointDrift (stopField τ (driftSlice b u)) s r ω x + V (r,x) ω) := by
  have hn : 0 ≤ n := by
    obtain ⟨ω,hω⟩ := hloc.exists
    exact (mul_nonneg (exp_pos _).le (abs_nonneg _)).trans (hω 0 bot_le bot_le 0)
  have hg : PredictableField F (stopField τ (driftSlice b u)) :=
    hu.predictable.stoppedDiffusion hτ hB.1
  have hb := hu.predictable.stoppedDiffusion hτ hB.2
  obtain ⟨M,_,h⟩ := stopped_envelope hu.predictable hτ hB hH κ hn hloc
  obtain ⟨V,hV⟩ := exists_version W hb s
  refine ⟨V,hV,fun r hr => ?_⟩
  exact restart_spatial W hg hb f h κ.property.le (lt_add_one _) hr.1 hr.2
    (fun t _ => hu.heatContinuation_mild hτ ht hB hH κ hloc t) hV

end SheTheorem
