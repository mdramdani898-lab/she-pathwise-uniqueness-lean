module

public import SheTheorem.IndicatorClosure

@[expose] public section
open MeasureTheory Set
open scoped NNReal ENNReal
namespace SheTheorem
variable {Ω : Type*} {m : MeasurableSpace Ω} (F : Filtration ℝ≥0 m)

def nativeCoordinates (p : ℝ × Ω × ℝ) : (ℝ≥0 × Ω) × ℝ :=
  ((p.1.toNNReal, p.2.1), p.2.2)

private def boxCell (n : ℕ) : SpatialCell :=
  ⟨Icc (-(n : ℝ)) n, measurableSet_Icc, measure_Icc_lt_top.ne⟩

theorem measurable_nativeCoordinates_box (n : ℕ) :
    @Measurable (positiveBox Ω n) ((ℝ≥0 × Ω) × ℝ)
      ((MeasurableSpace.generateFrom (predictableBlocks F)).comap Subtype.val)
      (F.predictable.prod inferInstance) (fun p => nativeCoordinates p.val) := by
  let M := MeasurableSpace.generateFrom (predictableBlocks F)
  let : MeasurableSpace (positiveBox Ω n) := M.comap Subtype.val
  have block {S} (h : S ∈ predictableBlocks F) :
      MeasurableSet ((Subtype.val : positiveBox Ω n → _) ⁻¹' S) :=
    ⟨S, MeasurableSpace.measurableSet_generateFrom h, rfl⟩
  apply Measurable.prodMk
  · rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
    apply measurableSpace_le_predictable_of_measurableSet
    · intro A hA
      change MeasurableSet {p : positiveBox Ω n | (nativeCoordinates p.val).1 ∈ {⊥} ×ˢ A}
      convert MeasurableSet.empty using 1
      ext p
      have hp : 0 < p.val.1 := p.property.1.1
      simp [nativeCoordinates, Real.toNNReal_eq_zero, hp.not_ge]
    · intro s A hA
      change MeasurableSet {p : positiveBox Ω n | (nativeCoordinates p.val).1 ∈ Ioi s ×ˢ A}
      by_cases hs : s ≤ (n : ℝ≥0)
      · convert block (S := predictableBlock s n A (boxCell n)) ⟨s,n,hs,A,hA,_,rfl⟩ using 1
        ext p
        have hp := p.property
        have ht : p.val.1 ≤ n := hp.1.2
        have hx : p.val.2.2 ∈ (boxCell n).carrier := hp.2.2
        simp [nativeCoordinates, predictableBlock, mem_Ioc, ht, hx, ← NNReal.coe_lt_coe]
      · convert MeasurableSet.empty using 1
        ext p
        have hp := p.property
        have h : ¬ s < p.val.1.toNNReal := by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hp.1.1.le]
          exact not_lt_of_ge (hp.1.2.trans (by exact_mod_cast (le_of_not_ge hs)))
        simp [nativeCoordinates, h]
  · intro D hD
    let E : SpatialCell := ⟨D ∩ (boxCell n).carrier, hD.inter (boxCell n).measurable,
      ne_top_of_le_ne_top (boxCell n).finiteVolume (measure_mono inter_subset_right)⟩
    convert block (S := predictableBlock 0 n univ E)
      ⟨0,n,bot_le,univ,MeasurableSet.univ,E,rfl⟩ using 1
    ext p
    have ht : p.val.1 ∈ Ioc 0 (n : ℝ) := p.property.1
    have hx : p.val.2.2 ∈ (boxCell n).carrier := p.property.2.2
    simp [predictableBlock, E, ht, hx]

theorem positiveBox_native_indicator {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ)
    {S : Set ((ℝ≥0 × Ω) × ℝ)} (hS : MeasurableSet[F.predictable.prod inferInstance] S) :
    HasIndicator (elementarySubspace P F).topologicalClosure
      (positiveBox Ω n ∩ nativeCoordinates ⁻¹' S) := by
  obtain ⟨T,hT,he⟩ := measurable_nativeCoordinates_box F n hS
  have eq : positiveBox Ω n ∩ nativeCoordinates ⁻¹' S = positiveBox Ω n ∩ T := by
    ext p
    by_cases hp : p ∈ positiveBox Ω n
    · have hh := Set.ext_iff.mp he (⟨p,hp⟩ : positiveBox Ω n)
      exact and_congr_right fun _ => hh.symm
    · simp [hp]
  rw [eq]
  exact positiveBox_generated_indicator n hT

end SheTheorem
