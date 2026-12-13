module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section
open MeasureTheory Filter Topology
namespace SheTheorem

variable {Ω₁ Ω₂ Z : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Z]
  {P : Measure Ω₁} {Q : Measure Ω₂} {X : Ω₁ → Z} {X' : Ω₂ → Z}

/-- A common deterministic subsequence identifies both scalar limits as
the same measurable function of the input. No regularity of Z is needed. -/
theorem common_measurable_limit {f : ℕ → Z → ℝ} (hf : ∀ n, Measurable (f n))
    {Y : Ω₁ → ℝ} {Y' : Ω₂ → ℝ}
    (h : TendstoInMeasure P (fun n => f n ∘ X) atTop Y)
    (h' : TendstoInMeasure Q (fun n => f n ∘ X') atTop Y') :
    ∃ g : Z → ℝ, Measurable g ∧ Y =ᵐ[P] g ∘ X ∧ Y' =ᵐ[Q] g ∘ X' := by
  obtain ⟨n, hn, ha⟩ := h.exists_seq_tendsto_ae
  obtain ⟨k, hk, hb⟩ := (h'.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨fun z => limsup (fun i => f (n (k i)) z) atTop,
    Measurable.limsup (fun i => hf (n (k i))), ?_, ?_⟩
  · filter_upwards [ha] with ω hω
    exact (hω.comp hk.tendsto_atTop).limsup_eq.symm
  · filter_upwards [hb] with ω hω
    exact hω.limsup_eq.symm

private theorem map_pair_eq_of_common_function {E : Type*} [MeasurableSpace E]
    (hX : Measurable X) (hX' : Measurable X') (hlaw : P.map X = Q.map X')
    {g : Z → E} (hg : Measurable g) {Y : Ω₁ → E} {Y' : Ω₂ → E}
    (he : Y =ᵐ[P] g ∘ X) (he' : Y' =ᵐ[Q] g ∘ X') :
    P.map (fun ω => (X ω, Y ω)) = Q.map (fun ω => (X' ω, Y' ω)) := by
  let G (z : Z) := (z, g z)
  have hm : Measurable G := measurable_id.prodMk hg
  calc
    _ = P.map (G ∘ X) := Measure.map_congr (he.mono fun ω hω => congrArg (Prod.mk (X ω)) hω)
    _ = Q.map (G ∘ X') := by rw [← Measure.map_map hm hX, hlaw, Measure.map_map hm hX']
    _ = _ := Measure.map_congr (he'.symm.mono fun ω hω => congrArg (Prod.mk (X' ω)) hω)

theorem map_pair_eq_of_common_approximants
    (hX : Measurable X) (hX' : Measurable X') (hlaw : P.map X = Q.map X')
    {f : ℕ → Z → ℝ} (hf : ∀ n, Measurable (f n)) {Y : Ω₁ → ℝ} {Y' : Ω₂ → ℝ}
    (h : TendstoInMeasure P (fun n => f n ∘ X) atTop Y)
    (h' : TendstoInMeasure Q (fun n => f n ∘ X') atTop Y') :
    P.map (fun ω => (X ω, Y ω)) = Q.map (fun ω => (X' ω, Y' ω)) := by
  obtain ⟨_,hg,he,he'⟩ := common_measurable_limit hf h h'
  exact map_pair_eq_of_common_function hX hX' hlaw hg he he'

/-- Simultaneous transfer for a countable collection of observations, for
example dense deterministic times for a fixed test function. -/
theorem map_pair_eq_of_countable_approximants {ι : Type*} [Countable ι]
    (hX : Measurable X) (hX' : Measurable X') (hlaw : P.map X = Q.map X')
    {f : ι → ℕ → Z → ℝ} (hf : ∀ i n, Measurable (f i n))
    {Y : Ω₁ → ι → ℝ} {Y' : Ω₂ → ι → ℝ}
    (h : ∀ i, TendstoInMeasure P (fun n => f i n ∘ X) atTop (fun ω => Y ω i))
    (h' : ∀ i, TendstoInMeasure Q (fun n => f i n ∘ X') atTop (fun ω => Y' ω i)) :
    P.map (fun ω => (X ω, Y ω)) = Q.map (fun ω => (X' ω, Y' ω)) := by
  choose g hg he he' using fun i => common_measurable_limit (hf i) (h i) (h' i)
  have hm : Measurable (fun z i => g i z) := Measurable.of_eval hg
  apply map_pair_eq_of_common_function hX hX' hlaw hm
  · filter_upwards [ae_all_iff.mpr he] with ω hω
    exact funext hω
  · filter_upwards [ae_all_iff.mpr he'] with ω hω
    exact funext hω

end SheTheorem
