module
public import SheTheorem.WhiteNoise

@[expose] public section
open MeasureTheory Set
open scoped NNReal
namespace SheTheorem.Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}

theorem predictable_time :
    Measurable[F.predictable] (fun p : ℝ≥0 × Ω => p.1) := by
  apply measurable_of_Ioi
  intro a
  convert measurableSet_predictable_Ioi_prod (𝓕 := F) (i := a) MeasurableSet.univ using 1
  ext p
  simp

/-- Read a predictable input at time u capped by the observation time t. -/
theorem predictable_min (F : Filtration ℝ≥0 m) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    Measurable (fun z : (ℝ≥0 × Ω) × ℝ≥0 => (min z.1.1 z.2,z.1.2)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
  apply measurableSpace_le_predictable_of_measurableSet
  · intro A hA
    change MeasurableSet {z : (ℝ≥0 × Ω) × ℝ≥0 | (min z.1.1 z.2,z.1.2) ∈ {⊥} ×ˢ A}
    have h := measurableSet_predictable_singleton_bot_prod (𝓕 := F) hA
    have k := measurableSet_predictable_Ioi_prod (𝓕 := F) (i := 0) hA
    convert (h.prod (MeasurableSet.univ (α := ℝ≥0))).union (k.prod (measurableSet_singleton (0:ℝ≥0))) using 1
    ext ⟨⟨t,ω⟩,u⟩
    rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with e|e
    · subst t; simp
    · simp [e, e.ne', and_comm]
  · intro s A hA
    change MeasurableSet {z : (ℝ≥0 × Ω) × ℝ≥0 | (min z.1.1 z.2,z.1.2) ∈ Ioi s ×ˢ A}
    convert (measurableSet_predictable_Ioi_prod (𝓕 := F) hA).prod
      (measurableSet_Ioi (a := s)) using 1
    ext ⟨⟨t,ω⟩,u⟩
    simp [lt_min_iff, and_right_comm]

end SheTheorem.Picard
