module
public import SheTheorem.MildProjection
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section
open Topology Filter MeasureTheory Set Real
open scoped NNReal InnerProductSpace
noncomputable section
namespace SheTheorem
namespace WeightedConvolution
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {a : ℝ}

theorem space_locally_integrable (ha : 0 < a) (v : Space a) :
    LocallyIntegrable (v : ℝ → ℝ) volume := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial ha
  have h := (spatial_integrable_iff.mp ((Lp.memLp v).integrable (by norm_num))).locallyIntegrable
  have h' := h.continuous_mul ((continuous_stabilityWeight a).inv₀
    (fun x => (stabilityWeight_pos _ _).ne'))
  simpa only [Pi.inv_apply,inv_mul_cancel_left₀ (stabilityWeight_pos a _).ne'] using h'

/-- Equality as distributions identifies the weighted L² class with the
actual slice. Only the spatial test space needs a countable dense family. -/
theorem represents_of_tests (X : State P a) (U : Ω → ℝ → ℝ)
    (hp : ∀ᵐ ω ∂P, ∃ f : CTem, ∀ x, U ω x = f x) (ha : 0 < a)
    (h : ∀ φ, ∀ᵐ ω ∂P, ⟪testVector a φ,X ω⟫_ℝ = spacePair (U ω) φ.val) :
    Represents X U := by
  filter_upwards [common_test_event X U hp ha h,hp] with ω hw hv
  obtain ⟨f,hf⟩ := hv
  have hc : Continuous (U ω) := by
    rw [show U ω = f.toContinuousMap from funext hf]
    exact f.toContinuousMap.continuous
  have he : (X ω : ℝ → ℝ) =ᵐ[volume] U ω := by
    apply ae_eq_of_integral_contDiff_smul_eq (space_locally_integrable ha _) hc.locallyIntegrable
    intro ψ hψ hk
    let φ : SmoothTest := ⟨ψ,hψ,hk⟩
    have heq := (test_inner φ (X ω) (EventuallyEq.refl _ _)).symm.trans (hw φ)
    change (∫ x, ψ x • X ω x) = ∫ x, ψ x • U ω x
    simp only [smul_eq_mul,mul_comm (ψ _)]
    exact heq
  exact (withDensity_absolutelyContinuous volume _).ae_eq he

variable [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {T : ℝ≥0}
    {G B U : SolutionField Ω} {f : CTem} {M κ : ℝ}

/-- Convert back to the joint scalar Walsh version of the restart interface. -/
theorem localMildAt_of_represents (W : WhiteNoise P F) (hg : PredictableField F G)
    (hb : PredictableField F B) (h : RestartEnvelope P G B T M κ)
    (ha : 0 < a) (hk : 2*κ < a)
    (hU : Represents (originalState W hg hb f h ha hk le_rfl) (U T)) :
    LocalMildAt W hb f G U T := by
  obtain ⟨V,hV⟩ := exists_version W hb 0
  have hd : Represents (drift ha.le (h.second.1.state hg ha hk) 0 T) (pointDrift G 0 T) :=
    (h.second.1.drift_rows hg ha hk 0 le_rfl).2.agrees
  have hn : Represents (convolution W hb ha.le (h.second.2.input hb ha.le hk bot_le le_rfl))
      (fun ω x => V (T,x) ω) :=
    (hV.convolution_rows ha.le (h.second.2.input hb ha.le hk bot_le le_rfl)).agrees
  have he := ((represents_initial P ha f T).add hd).add hn
  refine ⟨V,hV,fun n => ?_⟩
  filter_upwards [hU,he] with ω hu hm
  exact ae_restrict_of_ae ((volume_ac a).ae_eq (hu.symm.trans hm))

end WeightedConvolution

open WeightedConvolution
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {S : ℝ≥0}
    {u : SolutionField Ω} {τ : Ω → WithTop ℝ≥0} {b σ : Coefficient} {f : CTem}
    [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}

/-- Lemma 2.4, fixed-time local mild representation of the stopped heat
continuation. The continuation uses u at τ and the deterministic heat orbit
thereafter. The forcing is kept on (0,τ]. The exceptional sample set may
depend on T, and spatial agreement is Lebesgue-a.e. on each bounded box. -/
theorem WeakSolution.heatContinuation_mild (hu : WeakSolution W b σ f u)
    (hτ : IsStoppingTime F τ) (ht : ∀ᵐ ω ∂P, τ ω ≤ ↑S) (hB : BorelCoefficients b σ)
    (hH : ConditionH b σ) {n : ℝ} (κ : PositiveExponent)
    (hloc : ∀ᵐ ω ∂P, ∀ q ≤ S, (q : WithTop ℝ≥0) ≤ τ ω →
      ∀ y, temWeight κ y * |u q ω y| ≤ n) (T : ℝ≥0) :
    LocalMildAt W (hu.predictable.stoppedDiffusion hτ hB.2) f
      (stopField τ (driftSlice b u)) (heatContinuation τ u) T := by
  have hg : PredictableField F (stopField τ (driftSlice b u)) :=
    hu.predictable.stoppedDiffusion hτ hB.1
  have hb := hu.predictable.stoppedDiffusion hτ hB.2
  have hL : ∀ᵐ ω ∂P, ∀ q ≤ T, (q : WithTop ℝ≥0) ≤ τ ω →
      ∀ y, temWeight κ y * |u q ω y| ≤ n := by
    filter_upwards [hloc,ht] with ω hw hs q _ hq
    exact hw _ (WithTop.coe_le_coe.mp (hq.trans hs)) hq
  have hn : 0 ≤ n := by
    obtain ⟨ω,hω⟩ := hL.exists
    exact (mul_nonneg (exp_pos _).le (abs_nonneg _)).trans (hω 0 bot_le bot_le 0)
  obtain ⟨M,_,h⟩ := stopped_envelope hu.predictable hτ hB hH κ hn hL
  let a := 2*κ.val+1
  have ha : 0 < a := by unfold a; have := κ.property; positivity
  have hk : 2*κ.val < a := lt_add_one _
  apply localMildAt_of_represents W hg hb h ha hk
  apply represents_of_tests _ _ _ ha
  · intro φ
    obtain ⟨hi,_,he⟩ := hu.heatContinuation_backward hτ ht hB hH κ hloc T φ
    have ho := original_test W hg hb f h ha hk (Backward.stopped_growth hH κ hL).1 φ hi
    filter_upwards [he,ho] with ω hw hm
    exact hm.trans hw.2.symm
  filter_upwards [(hu.heatContinuation_regular hτ).2.2.1] with ω hw
  obtain ⟨v,_,hv⟩ := hw
  exact ⟨v T,hv T⟩

end SheTheorem
