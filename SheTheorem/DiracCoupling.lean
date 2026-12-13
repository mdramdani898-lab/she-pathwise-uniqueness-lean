module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace SheTheorem
variable {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]

/-- Two independent copies of a probability law agree almost surely only for a point mass. -/
theorem prob_eq_dirac_of_ae_prod_diagonal [MeasurableSingletonClass Y]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (h : ∀ᵐ p ∂ν.prod ν, p.1 = p.2) :
    ∃ y, ν = Measure.dirac y := by
  have hsec : ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, x = y :=
    Measure.ae_ae_of_ae_prod h
  obtain ⟨x, hx⟩ := hsec.exists
  have hm : ∀ᵐ y ∂ν, y ∈ ({x} : Set Y) := by
    filter_upwards [hx] with y hxy
    exact mem_singleton_iff.mpr hxy.symm
  have hmass : ν ({x} : Set Y) = 1 :=
    (mem_ae_iff_prob_eq_one (measurableSet_singleton x)).mp hm
  refine ⟨x, ?_⟩
  calc
    ν = ν.restrict ({x} : Set Y) := (Measure.restrict_eq_self_of_ae_mem hm).symm
    _ = ν ({x} : Set Y) • Measure.dirac x := Measure.restrict_singleton ν x
    _ = Measure.dirac x := by rw [hmass, one_smul]

/-- Choose the atom on a measurable full set and use y0 elsewhere.
Measurability follows by evaluating the kernel on each measurable set. -/
theorem exists_measurable_of_ae_dirac (μ : Measure Z) (κ : Kernel Z Y)
    (y0 : Y) (h : ∀ᵐ z ∂μ, ∃ y, κ z = Measure.dirac y) :
    ∃ f : Z → Y, Measurable f ∧ ∀ᵐ z ∂μ, κ z = Measure.dirac (f z) := by
  classical
  obtain ⟨G, hGae, hGm, hGood⟩ := h.exists_measurable_mem
  let f : Z → Y := fun z => if hz : z ∈ G then (hGood z hz).choose else y0
  have heq (z : Z) (hz : z ∈ G) : κ z = Measure.dirac (f z) := by
    simpa only [f, dite_eq_left hz] using (hGood z hz).choose_spec
  refine ⟨f, ?_, ?_⟩
  · intro A hA
    have hEval : MeasurableSet ((fun z => κ z A) ⁻¹' ({1} : Set ℝ≥0∞)) :=
      (κ.measurable_coe hA) (measurableSet_singleton 1)
    have hPre : f ⁻¹' A =
        (G ∩ ((fun z => κ z A) ⁻¹' ({1} : Set ℝ≥0∞))) ∪
        (if y0 ∈ A then Gᶜ else ∅) := by
      ext z
      by_cases hz : z ∈ G
      · by_cases h0 : y0 ∈ A <;> simp [hz, h0, heq z hz, dirac_eq_one_iff_mem hA]
      · by_cases h0 : y0 ∈ A <;> simp [f, hz, h0]
    rw [hPre]
    refine (hGm.inter hEval).union ?_
    split
    · exact hGm.compl
    · exact MeasurableSet.empty
  · filter_upwards [hGae] with z hz
    exact heq z hz

theorem exists_measurable_of_compProd_diagonal [MeasurableSingletonClass Y]
    (μ : Measure Z) [SFinite μ] (κ : Kernel Z Y) [IsMarkovKernel κ] (y0 : Y)
    (h : ∀ᵐ p ∂(μ ⊗ₘ (κ ×ₖ κ)), p.2.1 = p.2.2) :
    ∃ f : Z → Y, Measurable f ∧ ∀ᵐ z ∂μ, κ z = Measure.dirac (f z) := by
  apply exists_measurable_of_ae_dirac μ κ y0
  have hw : ∀ᵐ z ∂μ, ∀ᵐ p ∂(κ ×ₖ κ) z, p.1 = p.2 :=
    Measure.ae_ae_of_ae_compProd h
  filter_upwards [hw] with z hz
  exact prob_eq_dirac_of_ae_prod_diagonal (κ z) (by simpa only [Kernel.prod_apply] using hz)

theorem ae_compProd_eq_graph [MeasurableEq Y]
    (μ : Measure Z) (κ : Kernel Z Y) {f : Z → Y} (hf : Measurable f)
    (h : ∀ᵐ z ∂μ, κ z = Measure.dirac (f z)) :
    ∀ᵐ p ∂(μ ⊗ₘ κ), p.2 = f p.1 := by
  apply Measure.ae_compProd_of_ae_ae
    (measurableSet_eq_fun measurable_snd (hf.comp measurable_fst))
  filter_upwards [h] with z hz
  rw [hz]
  simp [ae_dirac_eq]

/-- From equality of conditional copies to a selector and its graph under the joint law. -/
theorem exists_measurable_graph_of_compProd_diagonal [MeasurableEq Y]
    (μ : Measure Z) [SFinite μ] (κ : Kernel Z Y) [IsMarkovKernel κ] (y0 : Y)
    (h : ∀ᵐ p ∂(μ ⊗ₘ (κ ×ₖ κ)), p.2.1 = p.2.2) :
    ∃ f : Z → Y, Measurable f ∧ (∀ᵐ z ∂μ, κ z = Measure.dirac (f z)) ∧
      ∀ᵐ p ∂(μ ⊗ₘ κ), p.2 = f p.1 := by
  obtain ⟨f,hf,he⟩ := exists_measurable_of_compProd_diagonal μ κ y0 h
  exact ⟨f,hf,he,ae_compProd_eq_graph μ κ hf he⟩

end SheTheorem
