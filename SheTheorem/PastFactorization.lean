module

public import SheTheorem.PastCoupling
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace SheTheorem

variable {A B U V : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace U] [MeasurableSpace V] [StandardBorelSpace V]

/-- Starting from the one-copy independence, disintegrate its past law and
identify the projected kernel. The base measure need not be supplied as a
product. Only the projected state space needs to be standard Borel. -/
theorem past_kernel_of_indepFun (μ : Measure (A × B)) [IsProbabilityMeasure μ]
    (K : Kernel (A × B) U) [IsMarkovKernel K] {past : U → V} (hp : Measurable past)
    (h : IndepFun (fun q : (A × B) × U => (q.1.1, past q.2)) (fun q => q.1.2) (μ ⊗ₘ K)) :
    μ = μ.fst.prod μ.snd ∧ ∃ L : Kernel A V, IsMarkovKernel L ∧
      ⇑(K.map past) =ᵐ[μ] ⇑(Kernel.prodMkRight B L) := by
  let X := fun q : (A × B) × U => (q.1.1, past q.2)
  let Y := fun q : (A × B) × U => q.1.2
  have hx : Measurable X := measurable_fst.fst.prodMk (hp.comp measurable_snd)
  have hy : Measurable Y := measurable_fst.snd
  let ν := (μ ⊗ₘ K).map X
  have hν : IsProbabilityMeasure ν := ⟨by simp [ν, Measure.map_apply hx]⟩
  have hf : (μ ⊗ₘ K).map Prod.fst = μ := Measure.fst_compProd μ K
  have ha : ν.fst = μ.fst := by
    unfold ν Measure.fst
    rw [Measure.map_map measurable_fst hx]
    exact (Measure.map_map measurable_fst measurable_fst).symm.trans
      (congrArg (Measure.map Prod.fst) hf)
  have hb : (μ ⊗ₘ K).map Y = μ.snd :=
    (Measure.map_map measurable_snd measurable_fst).symm.trans
      (congrArg (Measure.map Prod.snd) hf)
  have hv : Nonempty V := nonempty_of_isProbabilityMeasure ν.snd
  let L := ν.condKernel
  have hd : μ.fst ⊗ₘ L = ν := by
    rw [← ha]
    exact ν.disintegrate ν.condKernel
  have hj : (μ ⊗ₘ K).map (fun q => (X q, Y q)) =
      ((μ.fst.prod μ.snd) ⊗ₘ Kernel.prodMkRight B L).map
        (fun p : (A × B) × V => ((p.1.1, p.2), p.1.2)) := by
    rw [map_reorder_compProd_past, hd,
      (indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable).mp h, hb]
  let undo := fun p : (A × V) × B => ((p.1.1, p.2), p.1.2)
  have hu : Measurable undo :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  have hr : Measurable (fun p : (A × B) × V => ((p.1.1, p.2), p.1.2)) :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  have e : μ ⊗ₘ K.map past = (μ.fst.prod μ.snd) ⊗ₘ Kernel.prodMkRight B L := by
    have e' := congrArg (Measure.map undo) hj
    rw [Measure.map_map hu (hx.prodMk hy), Measure.map_map hu hr] at e'
    change (μ ⊗ₘ K).map (Prod.map id past) =
      ((μ.fst.prod μ.snd) ⊗ₘ Kernel.prodMkRight B L).map id at e'
    rwa [← Measure.compProd_map hp, Measure.map_id] at e'
  have := Kernel.IsMarkovKernel.map K hp
  have he := congrArg Measure.fst e
  rw [Measure.fst_compProd, Measure.fst_compProd] at he
  refine ⟨he, L, inferInstance, Kernel.ae_eq_of_compProd_eq ?_⟩
  exact e.trans (congrArg (fun ρ => ρ ⊗ₘ Kernel.prodMkRight B L) he.symm)

/-- Future independence lifts from one sample to the two conditional copies. -/
theorem indepFun_copies_of_indepFun (μ : Measure (A × B)) [IsProbabilityMeasure μ]
    (K : Kernel (A × B) U) [IsMarkovKernel K] {past : U → V} (hp : Measurable past)
    (h : IndepFun (fun q : (A × B) × U => (q.1.1, past q.2)) (fun q => q.1.2) (μ ⊗ₘ K)) :
    IndepFun (fun p : (A × B) × (U × U) => (p.1.1, (past p.2.1, past p.2.2)))
      (fun p => p.1.2) (μ ⊗ₘ (K ×ₖ K)) := by
  obtain ⟨he, L, hL, hK⟩ := past_kernel_of_indepFun μ K hp h
  rw [he] at hK ⊢
  exact indepFun_copies_of_past_kernel μ.fst μ.snd K L hp hK

/-- Canonical coupling of a given joint law, conditioning on both base
coordinates. No choice of disintegration has to be supplied by the caller. -/
theorem indepFun_condKernel_copies [StandardBorelSpace U] [Nonempty U]
    (ν : Measure ((A × B) × U)) [IsProbabilityMeasure ν]
    {past : U → V} (hp : Measurable past)
    (h : IndepFun (fun q : (A × B) × U => (q.1.1, past q.2)) (fun q => q.1.2) ν) :
    IndepFun (fun p : (A × B) × (U × U) => (p.1.1, (past p.2.1, past p.2.2)))
      (fun p => p.1.2) (ν.fst ⊗ₘ (ν.condKernel ×ₖ ν.condKernel)) := by
  apply indepFun_copies_of_indepFun ν.fst ν.condKernel hp
  rwa [ν.disintegrate ν.condKernel]

end SheTheorem
