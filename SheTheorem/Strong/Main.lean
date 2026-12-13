module
public import SheTheorem.Strong.Diagonal
public import SheTheorem.Strong.Adapted
public import SheTheorem.WeakExistence.Existence

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
noncomputable section
namespace SheTheorem
open JointLaw Picard

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F}

variable [F.IsRightContinuous] [F.IsComplete P] {b σ : Coefficient} {f : CTem}

namespace JointLaw.Twins
variable {Ξ : Type*} [m' : MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 m'} [G.IsRightContinuous] [G.IsComplete Q]
    {U : WhiteNoise Q G} {X : Ξ → State}

/-- The compatible-coupling implication of Lemma 2.3, applied to a weak
solution retaining the code of the given noise. The selector uses only
the past at each time and the integral is taken against W itself. -/
theorem strong_of_coded (hx : Measurable X)
    (hn : SameNoise W Q (fun ω => (X ω).2)) (hi : Compatible Q X)
    (he : ∀ A ω, U.value A ω = decode W A (X ω).2)
    (hb : BorelCoefficients b σ) (h : ConditionH b σ)
    (hw : WeakSolution U b σ f (readPath (fun ω => (X ω).1))) :
    ∃ g : NoisePaths → FieldPath, Measurable g ∧
      P.map (fun ω => (code W ω,g (code W ω))) = law Q X ∧
      StrongSolution W b σ f (readPath (g ∘ code W)) := by
  obtain ⟨K,hK,g,mg,hs,hd,hl⟩ := graph hx hn hi he hb h hw
  obtain ⟨hp,ha⟩ := selector_predictable W K hs hd
  have hc : Copy U (fun ω => (X ω).1) W (g ∘ code W) :=
    decoded_copy hx he hw.predictable (noiseCoordinates_measurable W dictionary) hp hl
      (fun A => (decode_ae W A).symm)
  exact ⟨g,mg,hl,hc.weak hb.1 hb.2 h hw,ha⟩

end JointLaw.Twins

/-- A strong solution for the prescribed white noise on its original space. -/
theorem strong_existence (W : WhiteNoise P F) (hb : BorelCoefficients b σ)
    (h : ConditionH b σ) (f : CTem) : StrongExistence W b σ f := by
  obtain ⟨X,hx,U,hn,hi,he,hw⟩ := JointLaw.weak_existence_coded W hb h f
  obtain ⟨g,_,_,hu⟩ := JointLaw.Twins.strong_of_coded hx hn hi he hb h hw
  exact ⟨readPath (g ∘ code W),hu⟩

/-- Theorem 1.2. Every deterministic tempered initial function admits a strong
solution. Any two weak solutions on this filtered space driven by W with
that initial function agree simultaneously in time and space almost surely. -/
theorem theorem_1_2 (W : WhiteNoise P F) (hb : BorelCoefficients b σ)
    (h : ConditionH b σ) (f : CTem) :
    StrongExistence W b σ f ∧ PathwiseUnique W b σ f :=
  ⟨strong_existence W hb h f,pathwise_unique W hb h f⟩

end SheTheorem
