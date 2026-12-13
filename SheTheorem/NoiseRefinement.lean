module

public import SheTheorem.ElementaryIntegral

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal

namespace SheTheorem.WhiteNoise

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)

/-- A disjoint union agrees almost surely with the sum of the two noise values. -/
theorem value_union_ae (A B C : NoiseSet) (hd : Disjoint A.carrier B.carrier)
    (hC : C.carrier = A.carrier ∪ B.carrier) :
    ∀ᵐ ω ∂P, W.value C ω = W.value A ω + W.value B ω := by
  classical
  let X := fun ω => W.value C ω - W.value A ω - W.value B ω
  have hA : A.carrier ⊆ C.carrier := hC ▸ subset_union_left
  have hB : B.carrier ⊆ C.carrier := hC ▸ subset_union_right
  have hv : volume.real C.carrier = volume.real A.carrier + volume.real B.carrier := by
    rw [hC, measureReal_union hd B.measurable A.finiteVolume B.finiteVolume]
  have h := W.sum_secondMoment ![C, A, B] ![1, -1, -1]
  simp [Fin.sum_univ_succ, inter_eq_left.mpr hA, inter_eq_right.mpr hA,
    inter_eq_left.mpr hB, inter_eq_right.mpr hB, hd.inter_eq, hd.symm.inter_eq,
    hv] at h
  have hzero : (∫ ω, X ω ^ 2 ∂P) = 0 := by
    simpa [X, sub_eq_add_neg, add_assoc] using h.2
  have hX : MemLp X 2 P := by simpa [X, sub_eq_add_neg, add_assoc] using h.1
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (X ω))
    ((memLp_two_iff_integrable_sq hX.aestronglyMeasurable).1 hX)).1 hzero
  filter_upwards [hae] with ω hω
  have hx : X ω = 0 := sq_eq_zero_iff.mp hω
  dsimp [X] at hx
  linarith

/-- Binary additivity as an equality in the quotient space L²(P). -/
theorem value_union_L2 (A B C : NoiseSet) (hd : Disjoint A.carrier B.carrier)
    (hC : C.carrier = A.carrier ∪ B.carrier) :
    (W.secondMoment C).1.toLp (W.value C) =
      (W.secondMoment A).1.toLp (W.value A) + (W.secondMoment B).1.toLp (W.value B) := by
  rw [← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (W.value_union_ae A B C hd hC)

/-- The finite union as a valid index of the given noise. -/
def unionIndex {ι : Type*} (S : Finset ι) (A : ι → NoiseSet) : NoiseSet where
  carrier := ⋃ i ∈ S, (A i).carrier
  measurable := S.measurableSet_biUnion fun i _ => (A i).measurable
  finiteVolume := measure_biUnion_ne_top S.finite_toSet fun i _ => (A i).finiteVolume
  nonnegTime := by
    intro p hp
    obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hp
    exact (A i).nonnegTime p hi

/-- Finite additivity for a fixed pairwise-disjoint family of noise sets. -/
theorem value_finset_union_ae {ι : Type*} (S : Finset ι) (A : ι → NoiseSet)
    (hd : (S : Set ι).PairwiseDisjoint fun i => (A i).carrier) :
    ∀ᵐ ω ∂P, W.value (unionIndex S A) ω = ∑ i ∈ S, W.value (A i) ω := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    let E := unionIndex ∅ A
    have hE : E.carrier = ∅ := by simp [E, unionIndex]
    filter_upwards [W.value_union_ae E E E (by simp [hE]) (by simp [hE])] with ω h
    change W.value E ω = _
    simp only [Finset.sum_empty]
    linarith
  | @insert i S hi ih =>
    have hd' : (insert i (S : Set ι)).PairwiseDisjoint fun j => (A j).carrier := by
      simpa only [Finset.coe_insert] using hd
    have hsplit := W.value_union_ae (A i) (unionIndex S A) (unionIndex (insert i S) A)
      (by
        apply disjoint_iUnion_right.mpr
        intro j
        apply disjoint_iUnion_right.mpr
        intro hj
        exact hd' (mem_insert i _) (mem_insert_of_mem _ hj) (fun h => hi (h ▸ hj)))
      (by simp only [unionIndex, Finset.set_biUnion_insert])
    have hdS : (S : Set ι).PairwiseDisjoint fun j => (A j).carrier :=
      fun _ ha _ hb hne => hd' (mem_insert_of_mem _ ha) (mem_insert_of_mem _ hb) hne
    filter_upwards [hsplit, ih hdS] with ω h hS
    rw [h, hS, Finset.sum_insert hi]

/-- One deterministic time refinement, including repeated endpoints. -/
theorem rectangle_split_ae (D : SpatialCell) {s u t : ℝ≥0} (hsu : s ≤ u) (hut : u ≤ t) :
    ∀ᵐ ω ∂P, W.value (D.rectangle s t) ω =
      W.value (D.rectangle s u) ω + W.value (D.rectangle u t) ω := by
  apply W.value_union_ae
  · exact Set.disjoint_left.mpr fun _ ha hb => (not_lt_of_ge ha.1.2) hb.1.1
  · change Ioc (s : ℝ) (t : ℝ) ×ˢ D.carrier = _ ×ˢ D.carrier ∪ _ ×ˢ D.carrier
    rw [← union_prod, Ioc_union_Ioc_eq_Ioc (show (s : ℝ) ≤ u from hsu) (show (u : ℝ) ≤ t from hut)]

/-- A fixed finite nondecreasing time grid telescopes on one full-measure event.
Only the successive inequalities inside the chosen finite grid are needed. -/
theorem rectangle_grid_ae (D : SpatialCell) (τ : ℕ → ℝ≥0) (n : ℕ)
    (hτ : ∀ i < n, τ i ≤ τ (i + 1)) :
    ∀ᵐ ω ∂P, W.value (D.rectangle (τ 0) (τ n)) ω =
      ∑ i ∈ Finset.range n, W.value (D.rectangle (τ i) (τ (i + 1))) ω := by
  induction n with
  | zero =>
    filter_upwards [W.rectangle_split_ae D (s := τ 0) le_rfl le_rfl] with ω hω
    simp only [Finset.range_zero, Finset.sum_empty]
    linarith
  | succ n ih =>
    have hstep : ∀ i < n, τ i ≤ τ (i + 1) := fun i hi => hτ i (Nat.lt_succ_of_lt hi)
    have hstart : τ 0 ≤ τ n := by
      clear ih hτ
      induction n with
      | zero => exact le_rfl
      | succ k hk =>
        exact (hk (fun i hi => hstep i (Nat.lt_succ_of_lt hi))).trans
          (hstep k (Nat.lt_succ_self k))
    filter_upwards [ih hstep, W.rectangle_split_ae D hstart (hτ n (Nat.lt_succ_self n))]
      with ω hsum hsplit
    rw [hsplit, hsum, Finset.sum_range_succ]

/-- Reusing the same random coefficient on each subinterval leaves the elementary
integral unchanged almost surely. No moment assumptions are needed for this identity. -/
theorem blockIntegral_grid_ae (D : SpatialCell) (τ : ℕ → ℝ≥0) (n : ℕ)
    (hτ : ∀ i < n, τ i ≤ τ (i + 1)) (η : Ω → ℝ) :
    ∀ᵐ ω ∂P, blockIntegral W D (τ 0) (τ n) η ω =
      ∑ i ∈ Finset.range n, blockIntegral W D (τ i) (τ (i + 1)) η ω := by
  filter_upwards [W.rectangle_grid_ae D τ n hτ] with ω hω
  simp only [blockIntegral, hω, Finset.mul_sum]

end SheTheorem.WhiteNoise
