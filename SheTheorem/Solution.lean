module

public import SheTheorem.LocalIntegral
public import SheTheorem.Coefficients
public import SheTheorem.ContinuousPaths
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
open MeasureTheory Set
open scoped NNReal
noncomputable section
namespace SheTheorem

abbrev SolutionField (Ω : Type*) := ℝ≥0 → Ω → ℝ → ℝ

open scoped ContDiff in
/-- Real smooth compactly supported test functions on the line. -/
structure SmoothTest where
  val : ℝ → ℝ
  smooth : ContDiff ℝ ∞ val
  compact : HasCompactSupport val

instance : CoeFun SmoothTest (fun _ => ℝ → ℝ) := ⟨SmoothTest.val⟩

def SmoothTest.second (φ : SmoothTest) : ℝ → ℝ := deriv (deriv φ.val)

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 m}

/-- All slices of one sample belong to the same continuous tempered path.
No path condition is imposed on the exceptional samples. -/
def TemperedPaths (P : Measure Ω) (u : SolutionField Ω) : Prop :=
  ∀ᵐ ω ∂P, ∃ v : ℝ≥0 → CTem, Continuous v ∧ ∀ t x, u t ω x = v t x

def spacePair (g ψ : ℝ → ℝ) : ℝ := ∫ x : ℝ, g x * ψ x

def testedDiffusion (σ : Coefficient) (u : SolutionField Ω) (φ : SmoothTest) :
    SolutionField Ω := fun t ω x => φ x * σ (t,x,u t ω x)

def driftSlice (b : Coefficient) (u : SolutionField Ω) (t : ℝ≥0) (ω : Ω) (x : ℝ) : ℝ :=
  b (t,x,u t ω x)

/-- The time variable is real to use ordinary Lebesgue measure on (0,t]. -/
def weakDrift (b : Coefficient) (u : SolutionField Ω) (φ : SmoothTest) (ω : Ω) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * spacePair (u s.toNNReal ω) φ.second +
    spacePair (driftSlice b u s.toNNReal ω) φ.val

def driftIntegral (b : Coefficient) (u : SolutionField Ω) (φ : SmoothTest) (ω : Ω)
    (t : ℝ≥0) : ℝ := ∫ s in Ioc (0 : ℝ) (t : ℝ), weakDrift b u φ ω s

/-- Definedness of the integrals used for a single test. This rules out relying
on default values of Bochner integrals outside their domain. -/
structure TestDomain (P : Measure Ω) (F : Filtration ℝ≥0 m) (b σ : Coefficient)
    (f : CTem) (u : SolutionField Ω) (φ : SmoothTest) : Prop where
  predictable : PredictableField F (testedDiffusion σ u φ)
  localL2 : LocallySquareIntegrable P (testedDiffusion σ u φ)
  initial : Integrable (fun x => f x * φ x) volume
  deterministic : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    Integrable (fun x => u t ω x * φ x) volume ∧
    Integrable (fun x => u t ω x * φ.second x) volume ∧
    Integrable (fun x => driftSlice b u t ω x * φ x) volume ∧
    IntegrableOn (weakDrift b u φ ω) (Ioc (0 : ℝ) (t : ℝ)) volume

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]

/-- Definition 1.1. The event in the equation may depend on the test function,
but is common to all times. The initial condition holds simultaneously in space. -/
structure WeakSolution (W : WhiteNoise P F) (b σ : Coefficient) (f : CTem)
    (u : SolutionField Ω) : Prop where
  predictable : PredictableField F u
  paths : TemperedPaths P u
  initial : HasInitialValue (ae P) u 0 f
  domain : ∀ φ : SmoothTest, TestDomain P F b σ f u φ
  equation : ∀ φ : SmoothTest, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    spacePair (u t ω) φ.val = spacePair f φ.val + driftIntegral b u φ ω t +
      localIntegral W (domain φ).predictable (domain φ).localL2 t ω

/-- Adaptation for each spatial coordinate to the completed right-continuous
natural filtration of the specified white noise. -/
structure StrongSolution (W : WhiteNoise P F) (b σ : Coefficient) (f : CTem)
    (u : SolutionField Ω) : Prop extends WeakSolution W b σ f u where
  adapted : ∀ x : ℝ, Adapted W.naturalFiltration (fun t ω => u t ω x)

/-- The noise, probability space, filtration and deterministic initial data are fixed. -/
def PathwiseUnique (W : WhiteNoise P F) (b σ : Coefficient) (f : CTem) : Prop :=
  ∀ u v : SolutionField Ω, WeakSolution W b σ f u → WeakSolution W b σ f v →
    PathsAgree (ae P) u v

def StrongExistence (W : WhiteNoise P F) (b σ : Coefficient) (f : CTem) : Prop :=
  ∃ u : SolutionField Ω, StrongSolution W b σ f u

end SheTheorem

namespace SheTheorem
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 m}
variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]

theorem localIntegral_zero_field (W : WhiteNoise P F) {H : SolutionField Ω}
    (h : PredictableField F H) (hL : LocallySquareIntegrable P H) (he : H = 0) :
    ∀ᵐ ω ∂P, ∀ t, localIntegral W h hL t ω = 0 := by
  subst H
  have hf : MemLp (zeroExtendField (0 : SolutionField Ω)) 2 (volume.prod (P.prod volume)) := by
    rw [show zeroExtendField (0 : SolutionField Ω) = 0 by funext p; simp [zeroExtendField]]
    exact MemLp.zero
  apply localIntegral_eq_continuous_version W h hL hf (X := fun _ _ => 0)
    (fun _ => continuous_const)
  intro t
  have heq : integralUpTo W h hf t = 0 := by
    apply norm_eq_zero.mp
    unfold integralUpTo
    rw [norm_predictableIntegral]
    have hz := timeWindow_memLp hf 0 t
    have e : zeroExtendField (timeWindow 0 t (0 : SolutionField Ω)) = 0 := by
      funext p
      simp [zeroExtendField,timeWindow]
    change ‖hz.toLp _‖ = 0
    simp [e]
  rw [heq]
  exact (Lp.coeFn_zero ℝ 2 P).symm

end SheTheorem
