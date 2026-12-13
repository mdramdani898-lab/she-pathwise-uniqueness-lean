module
public import SheTheorem.WeakExistence.PathTightness
public import SheTheorem.GlobalNoisePath
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw
open Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {f : CTem}
    {Y : ℕ → Ω → FieldPath} {b σ : Coefficient} {φ : StateMollifier} {γ : ℝ}

def noiseCoordinates (W : WhiteNoise P F) (D : ℕ → SpatialCell) (ω : Ω) : NoisePaths :=
  fun j => ⟨globalNoise W (D j) ω,globalNoise_continuous W (D j) ω⟩

theorem noiseCoordinates_measurable [F.IsComplete P] (W : WhiteNoise P F) (D : ℕ → SpatialCell) :
    Measurable (noiseCoordinates W D) := by
  apply Measurable.of_eval
  intro j
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (globalNoise_measurable W (D j) t).mono (F.le _) le_rfl

/-- The joint laws use the original noise on the same space as the solutions;
any measurable sequence of noise paths can be retained. Level zero is skipped. -/
theorem couple_family (hv : ∀ T, FamilyAt b σ φ W f T (fun n => readPath (Y n)))
    {N : Ω → NoisePaths} (hn : Measurable N) :
    ∃ (μ : ℕ → ProbabilityMeasure State) (ν : ProbabilityMeasure State)
      (k : ℕ → ℕ) (Z : ℕ → ℝ → State) (X : ℝ → State),
      (∀ n, (μ n : Measure State) = P.map (fun ω => (Y (n+1) ω,N ω))) ∧
      StrictMono k ∧ Tendsto (μ ∘ k) atTop (𝓝 ν) ∧ (ν : Measure State).snd = P.map N ∧
      (∀ n, Measurable (Z n)) ∧ Measurable X ∧
      (∀ n, (samplingLaw : Measure ℝ).map (Z n) = (μ (k n) : Measure State)) ∧
      (samplingLaw : Measure ℝ).map X = (ν : Measure State) ∧
      ∀ᵐ u ∂(samplingLaw : Measure ℝ), Tendsto (fun n => Z n u) atTop (𝓝 (X u)) := by
  have hm (n : ℕ) := measurable_path ((hv 0).predictable (n+1) (by omega))
  let μ (n : ℕ) : ProbabilityMeasure State :=
    ⟨P.map (fun ω => (Y (n+1) ω,N ω)),inferInstance⟩
  let ξ : ProbabilityMeasure NoisePaths :=
    ⟨P.map N,inferInstance⟩
  have ht : IsTightMeasureSet (range fun n => (μ n : Measure State).fst) := by
    have he : (fun n => (μ n : Measure State).fst) = fun n => P.map (Y (n+1)) :=
      funext fun n => Measure.fst_map_prodMk (hm n) hn
    rw [he]
    exact Strip.tight_paths hv
  obtain ⟨ν,k,Z,X,h⟩ := exists_coupling_of_fixed_noise μ ξ ht
    (fun n => Measure.snd_map_prodMk (hm n) hn)
  exact ⟨μ,ν,k,Z,X,fun _ => rfl,h⟩

/-- Instantiation with cumulative noises of an arbitrary countable family
of finite spatial cells. This statement does not assert reconstruction of
the white noise from a non-generating family of cells. -/
theorem regularized_coupling [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)
    (h : ConditionHAt b σ γ) (hb : Measurable b) (hs : Measurable σ) (φ : StateMollifier)
    (f : CTem) (D : ℕ → SpatialCell) :
    ∃ (Y : ℕ → Ω → FieldPath) (μ : ℕ → ProbabilityMeasure State) (ν : ProbabilityMeasure State)
      (k : ℕ → ℕ) (Z : ℕ → ℝ → State) (X : ℝ → State),
      (∀ T, FamilyAt b σ φ W f T (fun n => readPath (Y n))) ∧
      IsTightMeasureSet (range (fun n : ℕ => P.map (Y (n+1)))) ∧
      (∀ n, (μ n : Measure State) =
        P.map (fun ω => (Y (n+1) ω,noiseCoordinates W D ω))) ∧
      StrictMono k ∧ Tendsto (μ ∘ k) atTop (𝓝 ν) ∧
      (ν : Measure State).snd = P.map (noiseCoordinates W D) ∧
      (∀ n, Measurable (Z n)) ∧ Measurable X ∧
      (∀ n, (samplingLaw : Measure ℝ).map (Z n) = (μ (k n) : Measure State)) ∧
      (samplingLaw : Measure ℝ).map X = (ν : Measure State) ∧
      (∀ᵐ u ∂(samplingLaw : Measure ℝ), Tendsto (fun n => Z n u) atTop (𝓝 (X u))) ∧
      ∀ᵐ u ∂(samplingLaw : Measure ℝ), ∀ K : Set ℝ≥0, IsCompact K →
        (∀ a : PositiveExponent, TendstoUniformlyOn
          (fun n t => ((Z n u).1 t).weighted a) (fun t => ((X u).1 t).weighted a) atTop K) ∧
        (∀ j : ℕ, TendstoUniformlyOn (fun n t => (Z n u).2 j t) ((X u).2 j) atTop K) := by
  obtain ⟨Y,_,hv⟩ := regularized_paths W h hb hs φ f
  obtain ⟨μ,ν,k,Z,X,hμ,hk,ht,hν,hz,hx,hl,hl',ha⟩ := couple_family hv
    (noiseCoordinates_measurable W D)
  exact ⟨Y,μ,ν,k,Z,X,hv,Strip.tight_paths hv,hμ,hk,ht,hν,hz,hx,hl,hl',ha,
    ae_uniform_on_compacts ha⟩

end SheTheorem.JointLaw
