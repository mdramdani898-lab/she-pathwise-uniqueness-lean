module

public import Mathlib.MeasureTheory.Measure.Tight

@[expose] public section
open MeasureTheory TopologicalSpace
namespace SheTheorem

/-- Joint tightness needs no independence between the two coordinates. -/
theorem jointLawFamily_tight_of_marginals {ι X Y : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [MeasurableSpace Y] [TopologicalSpace Y]
    (ν : ι → Measure (X × Y))
    (hx : IsTightMeasureSet (Set.range (fun i => (ν i).fst)))
    (hy : IsTightMeasureSet (Set.range (fun i => (ν i).snd))) :
    IsTightMeasureSet (Set.range ν) := by
  apply IsTightMeasureSet.prodMk
  · apply hx.subset
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · apply hy.subset
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

theorem fixedMarginal_tight {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [IsCompletelyPseudoMetrizableSpace X] [SecondCountableTopology X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] : IsTightMeasureSet {μ} :=
  isTightMeasureSet_singleton

/-- Specialization to an approximating field coupled with a common noise law. -/
theorem jointLawFamily_tight_of_fixed_snd {ι X Y : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [MeasurableSpace Y] [TopologicalSpace Y]
    [IsCompletelyPseudoMetrizableSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    (ν : ι → Measure (X × Y)) (μ : Measure Y) [IsFiniteMeasure μ]
    (hx : IsTightMeasureSet (Set.range (fun i => (ν i).fst)))
    (hy : ∀ i, (ν i).snd = μ) : IsTightMeasureSet (Set.range ν) := by
  apply jointLawFamily_tight_of_marginals ν hx
  apply (fixedMarginal_tight μ).subset
  rintro _ ⟨i,rfl⟩
  exact hy i

end SheTheorem
