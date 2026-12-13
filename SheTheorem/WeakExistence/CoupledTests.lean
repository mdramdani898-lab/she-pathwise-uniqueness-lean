module
public import SheTheorem.WeakExistence.EnergyTestLimit

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw
open Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {Y : Ω → FieldPath}

variable {b σ : Coefficient} {γ : ℝ} {f : CTem} {φ : StateMollifier}

def residual (b : Coefficient) (f : CTem) (ψ : SmoothTest) (T : ℝ≥0) (v : FieldPath) : ℝ :=
  spacePair (v T) ψ.val - (spacePair f ψ.val + driftIntegral b (readPath id) ψ v T)

namespace Coupling
variable (c : Coupling W b σ φ f)

theorem index_tendsto : Tendsto c.index atTop atTop :=
  (show StrictMono c.index from fun _ _ hij => Nat.succ_lt_succ (c.strict hij)).tendsto_atTop

/-- A single event of path convergence suffices for the deterministic terms.
This makes no assertion of convergence of stochastic integrals. -/
theorem test_limits (h : ConditionHAt b σ γ) (hb : Measurable b) (hs : Measurable σ) :
    ∀ᵐ u ∂sample, ∀ (ψ : SmoothTest) (T : ℝ≥0),
      Tendsto (fun n => driftIntegral b (readPath (c.path n)) ψ u T)
        atTop (𝓝 (driftIntegral b (readPath c.target) ψ u T)) ∧
      Tendsto (fun n => residual b f ψ T (c.path n u)) atTop (𝓝 (residual b f ψ T (c.target u))) ∧
      Tendsto (fun n => realEnergy
        (testedDiffusion (regularizeState φ σ (c.index n)) (readPath (c.path n)) ψ) T u)
        atTop (𝓝 (realEnergy (testedDiffusion σ (readPath c.target) ψ) T u)) ∧
      ∀ a : ℝ × ℝ → ℝ, Measurable a → (∃ M, ∀ z, ‖a z‖ ≤ M) →
        Tendsto (fun n => cross (regularizeState φ σ (c.index n)) ψ a (c.path n u) T)
          atTop (𝓝 (cross σ ψ a (c.target u) T)) := by
  filter_upwards [c.conv] with u hu ψ T
  have hp : Tendsto (fun n => c.path n u) atTop (𝓝 (c.target u)) :=
    (continuous_fst.tendsto _).comp hu
  have hd := drift_path_limit h hb hp ψ T
  have hk (n) : 0 < c.index n := Nat.succ_pos _
  refine ⟨hd,(pair_path_limit hp ψ T).sub (hd.const_add (spacePair f ψ.val)),
    energy_limit h hs φ hk c.index_tendsto hp ψ T,?_⟩
  rintro a ha ⟨M,hM⟩
  exact cross_limit h hs φ hk c.index_tendsto hp ψ T ha hM

theorem rectangle_cross (h : ConditionHAt b σ γ) (hb : Measurable b) (hs : Measurable σ)
    (A : NoiseSet) (ψ : SmoothTest) (T : ℝ≥0) :
    let a := A.carrier.indicator (fun _ => (1:ℝ))
    ∀ᵐ u ∂sample, Tendsto (fun n => cross (regularizeState φ σ (c.index n)) ψ a (c.path n u) T)
      atTop (𝓝 (cross σ ψ a (c.target u) T)) := by
  intro a
  have hm : Measurable a := measurable_const.indicator A.measurable
  filter_upwards [c.test_limits h hb hs] with u hu
  apply (hu ψ T).2.2.2 a hm
  exact ⟨1,fun z => by by_cases hz : z ∈ A.carrier <;> simp [a,hz]⟩

end Coupling
end SheTheorem.JointLaw
