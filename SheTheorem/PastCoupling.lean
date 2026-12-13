module

public import SheTheorem.DiracCoupling
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Probability.Independence.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal

namespace SheTheorem

variable {Z U V A B C : Type*} [MeasurableSpace Z] [MeasurableSpace U]
  [MeasurableSpace V] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

/-- Project both conditionally independent copies to their past, retaining the base. -/
theorem map_past_compProd_copies (μ : Measure Z) [SFinite μ] (K : Kernel Z U)
    [IsMarkovKernel K] {past : U → V} (hpast : Measurable past) :
    (μ ⊗ₘ (K ×ₖ K)).map (fun q : Z × (U × U) => (q.1, (past q.2.1, past q.2.2))) =
      μ ⊗ₘ ((K.map past) ×ₖ (K.map past)) := by
  rw [Kernel.map_prod_map K K hpast hpast, Measure.compProd_map (hpast.prodMap hpast)]
  rfl

/-- Adjoining a kernel that reads only the first coordinate preserves the
product law with the second coordinate. -/
theorem map_reorder_compProd_past (α : Measure A) (β : Measure B)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] (K : Kernel A C) [IsMarkovKernel K] :
    ((α.prod β) ⊗ₘ Kernel.prodMkRight B K).map
        (fun p : (A × B) × C => ((p.1.1, p.2), p.1.2)) =
      (α ⊗ₘ K).prod β := by
  classical
  symm
  apply Measure.prod_eq
  intro S T hS hT
  have hm : Measurable (fun p : (A × B) × C => ((p.1.1, p.2), p.1.2)) :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  rw [Measure.map_apply hm (hS.prod hT), Measure.compProd_apply (hm (hS.prod hT)),
    Measure.compProd_apply hS]
  let g := T.indicator (fun _ => (1 : ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hT
  have ht : ∫⁻ b, g b ∂β = β T := by simp [g, lintegral_indicator hT]
  rw [← ht, ← lintegral_prod_mul
    (Kernel.measurable_kernel_prodMk_left (κ := K) hS).aemeasurable hg.aemeasurable]
  apply lintegral_congr
  rintro ⟨a,b⟩
  rw [Kernel.prodMkRight_apply]
  by_cases hb : b ∈ T
  · simp [g, hb, Set.preimage, Set.mem_prod]
  · simp [g, hb, Set.preimage, Set.mem_prod]

/-- Recover independence from a joint law with specified probability marginals. -/
theorem indepFun_of_paired_law {ρ : Measure Z} [IsFiniteMeasure ρ]
    {α : Measure A} {β : Measure B} [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    {X : Z → A} {Y : Z → B} (hx : Measurable X) (hy : Measurable Y)
    (h : ρ.map (fun z => (X z, Y z)) = α.prod β) : IndepFun X Y ρ := by
  have hX : ρ.map X = α := by
    have e := congrArg (Measure.map Prod.fst) h
    rw [Measure.map_map measurable_fst (hx.prodMk hy), Measure.map_fst_prod,
      measure_univ, one_smul] at e
    exact e
  have hY : ρ.map Y = β := by
    have e := congrArg (Measure.map Prod.snd) h
    rw [Measure.map_map measurable_snd (hx.prodMk hy), Measure.map_snd_prod,
      measure_univ, one_smul] at e
    exact e
  rw [indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable, hX, hY]
  exact h

theorem indepFun_compProd_past (α : Measure A) (β : Measure B)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] (K : Kernel A C) [IsMarkovKernel K] :
    IndepFun (fun p : (A × B) × C => (p.1.1, p.2)) (fun p => p.1.2)
      ((α.prod β) ⊗ₘ Kernel.prodMkRight B K) :=
  indepFun_of_paired_law (measurable_fst.fst.prodMk measurable_snd) measurable_fst.snd
    (map_reorder_compProd_past α β K)

/-- If the projected conditional law factors through the past almost everywhere,
the future is independent of the enlarged past of both copies. -/
theorem indepFun_copies_of_past_kernel (α : Measure A) (β : Measure B)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (K : Kernel (A × B) U) [IsMarkovKernel K] (L : Kernel A V) [IsMarkovKernel L]
    {past : U → V} (hpast : Measurable past)
    (h : ⇑(K.map past) =ᵐ[α.prod β] ⇑(Kernel.prodMkRight B L)) :
    IndepFun (fun p : (A × B) × (U × U) => (p.1.1, (past p.2.1, past p.2.2)))
      (fun p => p.1.2) ((α.prod β) ⊗ₘ (K ×ₖ K)) := by
  let project := fun q : (A × B) × (U × U) => (q.1, (past q.2.1, past q.2.2))
  let reorder := fun p : (A × B) × (V × V) => ((p.1.1, p.2), p.1.2)
  have hp : Measurable project :=
    measurable_fst.prodMk ((hpast.comp measurable_snd.fst).prodMk (hpast.comp measurable_snd.snd))
  have hr : Measurable reorder :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  have he : ((α.prod β) ⊗ₘ (K ×ₖ K)).map project =
      (α.prod β) ⊗ₘ Kernel.prodMkRight B (L ×ₖ L) := by
    rw [show ((α.prod β) ⊗ₘ (K ×ₖ K)).map project = _ from
      map_past_compProd_copies (α.prod β) K hpast]
    apply Measure.compProd_congr
    filter_upwards [h] with ab hab
    rw [Kernel.prod_apply, Kernel.prodMkRight_apply, Kernel.prod_apply, hab,
      Kernel.prodMkRight_apply]
  apply indepFun_of_paired_law (α := α ⊗ₘ (L ×ₖ L)) (β := β)
    (measurable_fst.fst.prodMk hp.snd) measurable_fst.snd
  change ((α.prod β) ⊗ₘ (K ×ₖ K)).map (reorder ∘ project) = _
  rw [← Measure.map_map hr hp, he]
  exact map_reorder_compProd_past α β (L ×ₖ L)

end SheTheorem
