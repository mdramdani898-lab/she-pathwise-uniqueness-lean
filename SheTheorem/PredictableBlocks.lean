module
public import SheTheorem.PredictableSupport

@[expose] public section
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ≥0 m} {s t : ℝ≥0} {A : Set Ω}

/-- A predictable rectangle in ambient time, sample, space coordinates. -/
def predictableBlock (s t : ℝ≥0) (A : Set Ω) (D : SpatialCell) : Set (ℝ × Ω × ℝ) :=
  Ioc (s : ℝ) (t : ℝ) ×ˢ (A ×ˢ D.carrier)

def blockRep (hst : s ≤ t) (hA : MeasurableSet[F s] A) (D : SpatialCell) : GridRep P F :=
  let G : ElementaryGrid 1 := ⟨fun _ => s, fun _ => t, fun _ => hst, by
    intro i j hij
    exact False.elim ((lt_irrefl i) (Subsingleton.elim j i ▸ hij))⟩
  ⟨1, G, fun _ => ⟨1, fun _ => D, fun _ => A.indicator (fun _ => (1 : ℝ)),
    fun _ => measurable_const.indicator hA, fun _ =>
      memLp_indicator_const 2 ((F.le s _ hA).nullMeasurableSet) 1 (.inr (measure_ne_top P A))⟩⟩

theorem blockRep_field (hst : s ≤ t) (hA : MeasurableSet[F s] A) (D : SpatialCell) :
    let r := blockRep (P := P) hst hA D
    r.grid.productField r.data = (predictableBlock s t A D).indicator (fun _ => (1 : ℝ)) := by
  funext p
  classical
  by_cases ht : p.1 ∈ Ioc (s : ℝ) (t : ℝ) <;> by_cases ha : p.2.1 ∈ A <;>
    by_cases hd : p.2.2 ∈ D.carrier <;>
    simp [blockRep, ElementaryGrid.productField, ElementaryGrid.field, ElementarySlab.spatial,
      predictableBlock, indicator, ht, ha, hd]
  change (∑ _ : Fin 1, ((Finset.univ : Finset (Fin 1)).card : ℝ)) = 1
  simp

theorem predictableBlock_memLp (hst : s ≤ t) (hA : MeasurableSet[F s] A) (D : SpatialCell) :
    MemLp ((predictableBlock s t A D).indicator (fun _ => (1 : ℝ))) 2
      ((volume : Measure ℝ).prod (P.prod volume)) := by
  let r := blockRep (P := P) hst hA D
  rw [← blockRep_field (P := P) hst hA D]
  exact r.grid.field_memLp r.data

theorem predictableBlock_mem_elementary (hst : s ≤ t) (hA : MeasurableSet[F s] A)
    (D : SpatialCell) :
    (predictableBlock_memLp (P := P) hst hA D).toLp _ ∈ elementarySubspace P F := by
  let r := blockRep (P := P) hst hA D
  refine ⟨r, MemLp.toLp_congr (r.grid.field_memLp r.data) _ ?_⟩
  exact Filter.Eventually.of_forall (congrFun (blockRep_field hst hA D))

/-- Finite spatial measure is sufficient for the positive-time generators. -/
def predictableBlocks (F : Filtration ℝ≥0 m) : Set (Set (ℝ × Ω × ℝ)) :=
  {B | ∃ s t : ℝ≥0, s ≤ t ∧ ∃ A, MeasurableSet[F s] A ∧ ∃ D, B = predictableBlock s t A D}

theorem predictableBlocks_isPiSystem (F : Filtration ℝ≥0 m) : IsPiSystem (predictableBlocks F) := by
  rintro _ ⟨s,t,hst,A,hA,D,rfl⟩ _ ⟨u,v,huv,B,hB,E,rfl⟩ ⟨p,hp,hq⟩
  have ht : (s : ℝ) < p.1 ∧ p.1 ≤ t := hp.1
  have hu : (u : ℝ) < p.1 ∧ p.1 ≤ v := hq.1
  refine ⟨max s u, min t v, ?_, A ∩ B,
    (F.mono (le_max_left s u) _ hA).inter (F.mono (le_max_right s u) _ hB),
    ⟨D.carrier ∩ E.carrier, D.measurable.inter E.measurable,
      ne_top_of_le_ne_top D.finiteVolume (measure_mono inter_subset_left)⟩, ?_⟩
  · exact_mod_cast ((max_lt ht.1 hu.1).le.trans (le_min ht.2 hu.2))
  · ext z
    simp only [predictableBlock, mem_inter_iff, mem_prod, mem_Ioc, NNReal.coe_max,
      NNReal.coe_min, max_lt_iff, le_min_iff]
    tauto

/-- Positive-time box for the relative complement step of the generating-class argument. -/
def positiveBox (Ω : Type*) (n : ℕ) : Set (ℝ × Ω × ℝ) :=
  Ioc 0 (n : ℝ) ×ˢ (univ ×ˢ Icc (-(n : ℝ)) n)

theorem positiveBox_mem_blocks (F : Filtration ℝ≥0 m) (n : ℕ) :
    positiveBox Ω n ∈ predictableBlocks F := by
  refine ⟨0, n, bot_le, univ, MeasurableSet.univ,
    ⟨Icc (-(n : ℝ)) n, measurableSet_Icc, measure_Icc_lt_top.ne⟩, ?_⟩
  simp [positiveBox, predictableBlock]

theorem exists_grid_indicator_of_mem_blocks {B : Set (ℝ × Ω × ℝ)}
    (hB : B ∈ predictableBlocks F) :
    ∃ r : GridRep P F, r.grid.productField r.data = B.indicator (fun _ => (1 : ℝ)) := by
  obtain ⟨s,t,hst,A,hA,D,rfl⟩ := hB
  exact ⟨_, blockRep_field hst hA D⟩

end SheTheorem
