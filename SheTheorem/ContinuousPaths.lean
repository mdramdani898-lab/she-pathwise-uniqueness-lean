module

public import SheTheorem.CTem
public import SheTheorem.Paths
public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Algebra.Order.Archimedean

@[expose] public section

open Filter
open scoped NNReal

namespace SheTheorem

/-- A countable dense set of observation times, including zero. -/
theorem denseRange_ratTime : DenseRange (fun q : ℚ => (q : ℝ).toNNReal) := by
  have hs : Function.Surjective Real.toNNReal := fun t => ⟨(t : ℝ), by simp⟩
  exact hs.denseRange.comp Rat.denseRange_cast continuous_real_toNNReal

/-- For almost surely continuous tempered paths, equality of the observed slices
at each time in a countable dense family yields pathwise equality. -/
theorem pathsAgree_of_dense_times
    {Ω Time ι : Type*} [TopologicalSpace Time] [Countable ι]
    {l : Filter Ω} [CountableInterFilter l] {u v : Time → Ω → CTem}
    (times : ι → Time) (hd : DenseRange times)
    (hu : ∀ᶠ ω in l, Continuous (fun t => u t ω))
    (hv : ∀ᶠ ω in l, Continuous (fun t => v t ω))
    (he : ∀ i, ∀ᶠ ω in l, u (times i) ω = v (times i) ω) :
    PathsAgree l (fun t ω x => u t ω x) (fun t ω x => v t ω x) := by
  apply ((hu.and hv).and (eventually_countable_forall.2 he)).mono
  rintro ω ⟨⟨huc, hvc⟩, hω⟩ t x
  have h := hd.equalizer huc hvc (funext hω)
  exact congrArg (fun f : CTem => f x) (congrFun h t)

end SheTheorem
