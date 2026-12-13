module
public import SheTheorem.Strong.Copies
public import SheTheorem.Linear.Pathwise

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
noncomputable section
namespace SheTheorem.JointLaw.Twins
open Picard

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F}

variable [F.IsComplete P]
    {Ξ : Type*} [m' : MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 m'} [G.IsRightContinuous] [G.IsComplete Q]
    {U : WhiteNoise Q G} {X : Ξ → State} {b σ : Coefficient} {f : CTem}

/-- Realize the conditional product on its completion. Pathwise uniqueness
gives equality of the continuous paths, simultaneously at all times. -/
theorem diagonal (μ : Measure NoisePaths) [IsProbabilityMeasure μ]
    (K : Kernel NoisePaths FieldPath) [IsMarkovKernel K]
    (hx : Measurable X) (hn : SameNoise W Q (fun ω => (X ω).2)) (hi : Compatible Q X)
    (he : ∀ A ω, U.value A ω = decode W A (X ω).2)
    (hl : μ ⊗ₘ K = law Q X)
    (hb : BorelCoefficients b σ) (h : ConditionH b σ)
    (hw : WeakSolution U b σ f (readPath (fun ω => (X ω).1))) :
    ∀ᵐ p ∂(μ ⊗ₘ (K ×ₖ K)), p.2.1 = p.2.2 := by
  let ρ := μ ⊗ₘ (K ×ₖ K)
  let D : NullMeasurableSpace Two ρ → Two := fun z => z
  have md : Measurable D := (measurable_id.nullMeasurable (μ := ρ)).measurable'
  have : IsProbabilityMeasure ρ.completion := ⟨show ρ univ = 1 from measure_univ⟩
  have e : ρ.completion.map D = ρ := by
    ext S hS
    rw [Measure.map_apply md hS]
    rfl
  obtain ⟨V,hu,hv⟩ := copies μ K md e hx hn hi he hl hb h hw
  have huq := pathwise_unique V hb h f _ _ hu hv
  change ∀ᵐ p ∂ρ.completion, (D p).2.1 = (D p).2.2
  filter_upwards [huq] with p hp
  exact ContinuousMap.ext fun t => CTem.ext (hp t)

/-- The conditional law given the whole noise is a point mass. The graph
identity records the complete joint law, not only the two marginals. -/
theorem graph (hx : Measurable X) (hn : SameNoise W Q (fun ω => (X ω).2))
    (hi : Compatible Q X) (he : ∀ A ω, U.value A ω = decode W A (X ω).2)
    (hb : BorelCoefficients b σ) (h : ConditionH b σ)
    (hw : WeakSolution U b σ f (readPath (fun ω => (X ω).1))) :
    ∃ (K : Kernel NoisePaths FieldPath) (_ : IsMarkovKernel K) (g : NoisePaths → FieldPath),
      Measurable g ∧ Single (P.map (code W) ⊗ₘ K) ∧
      (∀ᵐ z ∂P.map (code W), K z = Measure.dirac (g z)) ∧
      P.map (fun ω => (code W ω,g (code W ω))) = law Q X := by
  let ν := law Q X
  let μ := P.map (code W)
  have mc := noiseCoordinates_measurable W dictionary
  have : IsProbabilityMeasure ν := ⟨by simp [ν,law,Measure.map_apply (measurable_swap.comp hx)]⟩
  have : IsProbabilityMeasure μ := ⟨by simp [μ,Measure.map_apply mc]⟩
  let y0 : FieldPath := ContinuousMap.const ℝ≥0 f
  let : Nonempty FieldPath := ⟨y0⟩
  let K := ν.condKernel
  have hbase : ν.fst = μ := base_law hx hn
  have hl : μ ⊗ₘ K = ν := by
    rw [← hbase]
    exact ν.disintegrate K
  have hd := diagonal μ K hx hn hi he hl hb h hw
  obtain ⟨g,mg,hg,hg'⟩ := exists_measurable_graph_of_compProd_diagonal μ K y0 hd
  refine ⟨K,inferInstance,g,mg,hl.symm ▸ law_single hx hi,hg,?_⟩
  let r := fun z : NoisePaths => (z,g z)
  have mr : Measurable r := measurable_id.prodMk mg
  change P.map (r ∘ code W) = ν
  rw [← Measure.map_map mr mc,show P.map (code W) = μ from rfl,← hbase,
    Measure.fst,Measure.map_map mr measurable_fst]
  rw [hl] at hg'
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  exact hg'.mono fun _ hz => Prod.ext rfl hz.symm

end SheTheorem.JointLaw.Twins
