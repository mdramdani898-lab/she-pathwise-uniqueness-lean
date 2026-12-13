module
public import SheTheorem.WalshStoppedEnergy
public import SheTheorem.ConvolutionMoments

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : SolutionField Ω} {τ : Ω → WithTop ℝ≥0}

theorem stopField_min (τ σ : Ω → WithTop ℝ≥0) (H : SolutionField Ω) :
    stopField (τ ⊓ σ) H = stopField τ (stopField σ H) := by
  funext q ω x
  simp only [stopField,Pi.inf_apply,le_inf_iff]
  split_ifs <;> simp_all

theorem LocallySquareIntegrable.stop (hL : LocallySquareIntegrable P H)
    (τ : Ω → WithTop ℝ≥0) : LocallySquareIntegrable P (stopField τ H) := by
  intro t
  filter_upwards [hL t] with ω hw
  rw [pathEnergy_stopField,stoppedProcess]
  apply ne_top_of_le_ne_top hw
  apply pathEnergy_mono
  have ht : min (t : WithTop ℝ≥0) (τ ω) ≠ ⊤ :=
    ((min_le_left ..).trans_lt (WithTop.coe_lt_top t)).ne
  exact (WithTop.untopA_le_iff ht).mpr (min_le_left ..)

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]

/-- The local Walsh integral commutes with any stopping time, including infinity.
No finite expected energy of the stopped integrand is required. -/
theorem localIntegral_stopField (W : WhiteNoise P F) (h : PredictableField F H)
    (hL : LocallySquareIntegrable P H) (hτ : IsStoppingTime F τ) :
    ∀ᵐ ω ∂P, ∀ t, localIntegral W (h.stopField hτ) (hL.stop τ) t ω =
      stoppedProcess (localIntegral W h hL) τ t ω := by
  apply localIntegral_unique W (h.stopField hτ) (hL.stop τ)
    (localIntegral_spec W (h.stopField hτ) (hL.stop τ)).1
  refine ⟨continuous_stopped_path τ (localIntegral_spec W h hL).1.1,?_⟩
  intro n t
  rw [stoppedProcess_stoppedProcess]
  let σ := energyStop (stopField τ H) n
  have hs : IsStoppingTime F σ := (h.stopField hτ).isStoppingTime_energyStop n
  have hst : IsStoppingTime F (σ ⊓ τ) := hs.min hτ
  have hi : MemLp (zeroExtendField (stopField (σ ⊓ τ) H)) 2
      (volume.prod (P.prod volume)) := by
    rw [stopField_min]
    exact (h.stopField hτ).memLp_energyStop n
  have he : integralUpTo W (h.stopField hst) hi t =
      integralUpTo W ((h.stopField hτ).stopField hs) ((h.stopField hτ).memLp_energyStop n) t := by
    congr 1
    exact stopField_min σ τ H
  have hEq := stopped_localIntegral_ae W h hL hst hi t
  rw [he] at hEq
  exact hEq

variable {u : SolutionField Ω} {b σ : Coefficient} {f : CTem} {W : WhiteNoise P F}

/-- This integrand includes the Laplacian only up to the stopping time.
The heat continuation contributes its own Laplacian after the stop. -/
def stoppedWeakDrift (τ : Ω → WithTop ℝ≥0) (b : Coefficient)
    (u : SolutionField Ω) (φ : SmoothTest) (ω : Ω) (q : ℝ) :=
  (1 / 2 : ℝ) * spacePair (stopField τ u q.toNNReal ω) φ.second +
    spacePair (stopField τ (driftSlice b u) q.toNNReal ω) φ.val

theorem stop_test (τ : Ω → WithTop ℝ≥0) (σ : Coefficient) (u : SolutionField Ω)
    (φ : SmoothTest) :
    stopField τ (testedDiffusion σ u φ) =
      fun q ω x => φ x * stoppedDiffusion τ σ u q ω x := by
  funext q ω x
  simp only [testedDiffusion,stoppedDiffusion,stopField]
  split <;> simp

private theorem stop_drift_indicator (τ : Ω → WithTop ℝ≥0) (b : Coefficient)
    (u : SolutionField Ω) (φ : SmoothTest) (ω : Ω) (t : ℝ≥0) :
    (Ioc (0:ℝ) t).indicator (stoppedWeakDrift τ b u φ ω) =
      (Ioc (0:ℝ) (min (t : WithTop ℝ≥0) (τ ω)).untopA).indicator (weakDrift b u φ ω) := by
  funext q
  have ht : min (t : WithTop ℝ≥0) (τ ω) ≠ ⊤ :=
    ((min_le_left ..).trans_lt (WithTop.coe_lt_top t)).ne
  have he : q ∈ Ioc (0:ℝ) (min (t : WithTop ℝ≥0) (τ ω)).untopA ↔
      q ∈ Ioc (0:ℝ) t ∧ (0 < q.toNNReal ∧ (q.toNNReal : WithTop ℝ≥0) ≤ τ ω) := by
    rw [mem_Ioc,← Real.toNNReal_le_iff_le_coe,WithTop.le_untopA_iff ht]
    simp only [le_min_iff,WithTop.coe_le_coe,Real.toNNReal_le_iff_le_coe,
      Real.toNNReal_pos,mem_Ioc]
    tauto
  by_cases hc : 0 < q.toNNReal ∧ (q.toNNReal : WithTop ℝ≥0) ≤ τ ω
  · simp only [indicator,he,hc,and_true,stoppedWeakDrift,weakDrift,spacePair,stopField,ite_true]; split <;> simp_all
  · simp only [indicator,he,hc,and_false,stoppedWeakDrift,spacePair,stopField,ite_false,zero_mul,integral_zero,mul_zero,add_zero,ite_self]

/-- First step of Lemma 2.4. For a given test, one event works at all times.
The process on the left is the stopped solution, before adding heat flow. -/
theorem WeakSolution.stopped_equation (hu : WeakSolution W b σ f u)
    (hτ : IsStoppingTime F τ) (φ : SmoothTest) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntegrableOn (stoppedWeakDrift τ b u φ ω) (Ioc (0:ℝ) t) ∧
      spacePair (stoppedProcess u τ t ω) φ.val = spacePair f φ.val +
        (∫ q in Ioc (0:ℝ) t, stoppedWeakDrift τ b u φ ω q) +
        localIntegral W ((hu.domain φ).predictable.stopField hτ)
          ((hu.domain φ).localL2.stop τ) t ω := by
  filter_upwards [hu.equation φ,(hu.domain φ).deterministic,
    localIntegral_stopField W (hu.domain φ).predictable (hu.domain φ).localL2 hτ]
    with ω he hd hi t
  let v := (min (t : WithTop ℝ≥0) (τ ω)).untopA
  constructor
  · rw [← integrable_indicator_iff measurableSet_Ioc,stop_drift_indicator,
      integrable_indicator_iff measurableSet_Ioc]
    exact (hd v).2.2.2
  rw [hi,← integral_indicator measurableSet_Ioc,stop_drift_indicator,
    integral_indicator measurableSet_Ioc]
  exact he v

end SheTheorem
