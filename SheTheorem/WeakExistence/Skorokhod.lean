module

public import SheTheorem.Vendor.Atlas.SkorokhodRepresentation
public import SheTheorem.WeakExistence.CTemPolish
public import SheTheorem.WeakExistence.Tightness
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal

noncomputable section
namespace SheTheorem

/-- The single sampling law used for all the variables in the representation. -/
def samplingLaw : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Icc 0 1), by constructor; simp [Real.volume_Icc]⟩

theorem samplingLaw_eq : (samplingLaw : Measure ℝ) = volume.restrict (Icc 0 1) := rfl

section General
variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Weak convergence uses the topology on probability measures, and each
pushforward here is an equality of measures on the entire state space. -/
theorem skorokhod_of_tendsto (μ : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure X)
    (h : Tendsto μ atTop (𝓝 ν)) :
    ∃ (Y : ℕ → ℝ → X) (Z : ℝ → X),
      (∀ n, Measurable (Y n)) ∧ Measurable Z ∧
      (∀ n, (samplingLaw : Measure ℝ).map (Y n) = (μ n : Measure X)) ∧
      (samplingLaw : Measure ℝ).map Z = (ν : Measure X) ∧
      ∀ᵐ u ∂(samplingLaw : Measure ℝ), Tendsto (fun n => Y n u) atTop (𝓝 (Z u)) :=
  MathlibExt.Probability.SkorokhodRepresentationWanted.skorokhod_representation μ ν h

theorem weak_subsequence_of_tight (μ : ℕ → ProbabilityMeasure X)
    (ht : IsTightMeasureSet (range fun n => (μ n : Measure X))) :
    ∃ (ν : ProbabilityMeasure X) (k : ℕ → ℕ), StrictMono k ∧ Tendsto (μ ∘ k) atTop (𝓝 ν) := by
  have hc : IsCompact (closure (range μ)) :=
    isCompact_closure_of_isTightMeasureSet (by simpa [Set.range] using ht)
  obtain ⟨ν, _, k, hk, h⟩ := hc.tendsto_subseq (x := μ)
    (fun n => subset_closure (mem_range_self n))
  exact ⟨ν,k,hk,h⟩

theorem skorokhod_subsequence_of_tight (μ : ℕ → ProbabilityMeasure X)
    (ht : IsTightMeasureSet (range fun n => (μ n : Measure X))) :
    ∃ (ν : ProbabilityMeasure X) (k : ℕ → ℕ) (Y : ℕ → ℝ → X) (Z : ℝ → X),
      StrictMono k ∧ Tendsto (μ ∘ k) atTop (𝓝 ν) ∧
      (∀ n, Measurable (Y n)) ∧ Measurable Z ∧
      (∀ n, (samplingLaw : Measure ℝ).map (Y n) = (μ (k n) : Measure X)) ∧
      (samplingLaw : Measure ℝ).map Z = (ν : Measure X) ∧
      ∀ᵐ u ∂(samplingLaw : Measure ℝ), Tendsto (fun n => Y n u) atTop (𝓝 (Z u)) := by
  obtain ⟨ν,k,hk,h⟩ := weak_subsequence_of_tight μ ht
  obtain ⟨Y,Z,hYZ⟩ := skorokhod_of_tendsto _ ν h
  exact ⟨ν,k,Y,Z,hk,h,hYZ⟩

end General

namespace JointLaw

abbrev NoisePaths := ℕ → C(ℝ≥0, ℝ)
abbrev State := C(ℝ≥0, CTem) × NoisePaths

-- Only active in this namespace or with 'open scoped SheTheorem.JointLaw'.
scoped instance fieldMeasurableSpace : MeasurableSpace C(ℝ≥0, CTem) := borel _
scoped instance fieldBorel : BorelSpace C(ℝ≥0, CTem) := ⟨rfl⟩
scoped instance realPathMeasurableSpace : MeasurableSpace C(ℝ≥0, ℝ) := borel _
scoped instance realPathBorel : BorelSpace C(ℝ≥0, ℝ) := ⟨rfl⟩
scoped instance fieldPolish : PolishSpace C(ℝ≥0, CTem) := CTem.pathPolishSpace

theorem statePolish : PolishSpace State := by infer_instance
theorem stateBorel : BorelSpace State := by infer_instance

/-- A fixed noise marginal passes to the weak limit by continuous projection. -/
theorem snd_eq_of_tendsto {μ : ℕ → ProbabilityMeasure State} {ν : ProbabilityMeasure State}
    (h : Tendsto μ atTop (𝓝 ν)) {ξ : ProbabilityMeasure NoisePaths}
    (hs : ∀ n, (μ n : Measure State).snd = (ξ : Measure NoisePaths)) :
    (ν : Measure State).snd = (ξ : Measure NoisePaths) := by
  have hp := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν h continuous_snd
  have he : (fun n => (μ n).map Prod.snd) = fun _ => ξ := by
    funext n
    exact Subtype.ext (hs n)
  rw [he] at hp
  exact congrArg (fun η : ProbabilityMeasure NoisePaths => (η : Measure NoisePaths))
    (tendsto_nhds_unique hp tendsto_const_nhds)

/-- Apply Prokhorov and Skorokhod to the joint law of the field and all noise
coordinates. Tightness is required only of the field marginal. -/
theorem exists_coupling_of_fixed_noise (μ : ℕ → ProbabilityMeasure State)
    (ξ : ProbabilityMeasure NoisePaths)
    (ht : IsTightMeasureSet (range fun n => (μ n : Measure State).fst))
    (hs : ∀ n, (μ n : Measure State).snd = (ξ : Measure NoisePaths)) :
    ∃ (ν : ProbabilityMeasure State) (k : ℕ → ℕ) (Y : ℕ → ℝ → State) (Z : ℝ → State),
      StrictMono k ∧ Tendsto (μ ∘ k) atTop (𝓝 ν) ∧
      (ν : Measure State).snd = (ξ : Measure NoisePaths) ∧
      (∀ n, Measurable (Y n)) ∧ Measurable Z ∧
      (∀ n, (samplingLaw : Measure ℝ).map (Y n) = (μ (k n) : Measure State)) ∧
      (samplingLaw : Measure ℝ).map Z = (ν : Measure State) ∧
      ∀ᵐ u ∂(samplingLaw : Measure ℝ), Tendsto (fun n => Y n u) atTop (𝓝 (Z u)) := by
  have ht' := jointLawFamily_tight_of_fixed_snd (fun n => (μ n : Measure State))
    (ξ : Measure NoisePaths) ht hs
  obtain ⟨ν,k,Y,Z,hk,h,hYZ⟩ := skorokhod_subsequence_of_tight μ ht'
  exact ⟨ν,k,Y,Z,hk,h,snd_eq_of_tendsto h (ξ := ξ) (fun n => hs (k n)),hYZ⟩

/-- A single event for all compact time intervals, every weighted uniform
coordinate of the field, and every noise coordinate. -/
theorem ae_uniform_on_compacts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → State} {Z : Ω → State}
    (h : ∀ᵐ u ∂P, Tendsto (fun n => Y n u) atTop (𝓝 (Z u))) :
    ∀ᵐ u ∂P, ∀ K : Set ℝ≥0, IsCompact K →
      (∀ a : PositiveExponent, TendstoUniformlyOn
        (fun n t => ((Y n u).1 t).weighted a) (fun t => ((Z u).1 t).weighted a) atTop K) ∧
      (∀ i : ℕ, TendstoUniformlyOn (fun n t => (Y n u).2 i t) ((Z u).2 i) atTop K) := by
  filter_upwards [h] with u hu
  intro K hK
  constructor
  · intro a
    let w : C(CTem, BoundedContinuousFunction ℝ ℝ) :=
      ⟨fun f => f.weighted a, CTem.continuous_iff_weighted.mp
        (continuous_id : Continuous (id : CTem → CTem)) a⟩
    have hc : Continuous (fun p : State => w.comp p.1) :=
      (ContinuousMap.continuous_postcomp w).comp continuous_fst
    exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
      ((hc.tendsto _).comp hu) K hK
  · intro i
    have hc : Continuous (fun p : State => p.2 i) := (continuous_apply i).comp continuous_snd
    exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
      ((hc.tendsto _).comp hu) K hK

end JointLaw
end SheTheorem
