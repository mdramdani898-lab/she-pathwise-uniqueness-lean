module

public import SheTheorem.PredictableBlocks

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal symmDiff
noncomputable section
namespace SheTheorem
variable {α : Type*} [m : MeasurableSpace α] {μ : Measure α}

/-- A finite-measure indicator represented in a specified ambient L² subspace. -/
def HasIndicator (V : Submodule ℝ (Lp ℝ 2 μ)) (s : Set α) : Prop :=
  ∃ (hs : MeasurableSet s) (hf : μ s ≠ ∞), indicatorConstLp 2 hs hf (1 : ℝ) ∈ V

namespace HasIndicator
variable {V : Submodule ℝ (Lp ℝ 2 μ)} {s t : Set α}

theorem empty : HasIndicator V ∅ := ⟨.empty, by simp, by simp⟩

theorem union (hs : HasIndicator V s) (ht : HasIndicator V t) (hd : Disjoint s t) :
    HasIndicator V (s ∪ t) := by
  obtain ⟨ms,fs,hs⟩ := hs
  obtain ⟨mt,ft,ht⟩ := ht
  exact ⟨ms.union mt, by finiteness, by
    rw [indicatorConstLp_disjoint_union (p := 2) ms mt fs ft hd]
    exact V.add_mem hs ht⟩

theorem diff (hs : HasIndicator V s) (ht : HasIndicator V t) (hm : t ⊆ s) :
    HasIndicator V (s \ t) := by
  obtain ⟨ms,fs,hs⟩ := hs
  obtain ⟨mt,ft,ht⟩ := ht
  have hd : μ (s \ t) ≠ ∞ := ne_top_of_le_ne_top fs (measure_mono sdiff_subset)
  refine ⟨ms.diff mt, hd, ?_⟩
  have he := indicatorConstLp_disjoint_union (μ := μ) (p := 2) (ms.diff mt) mt hd ft
    disjoint_sdiff_self_left (1 : ℝ)
  have hu : (s \ t) ∪ t = s := by grind
  have hv : indicatorConstLp (μ := μ) 2 ((ms.diff mt).union mt) (by finiteness) (1 : ℝ) ∈ V := by
    convert hs using 2
  rw [he] at hv
  simpa using V.sub_mem hv ht

theorem iUnion (hc : IsClosed (V : Set (Lp ℝ 2 μ))) {f : ℕ → Set α}
    (hm : Monotone f) (hf : ∀ n, HasIndicator V (f n)) (hfin : μ (⋃ n, f n) ≠ ∞) :
    HasIndicator V (⋃ n, f n) := by
  choose ms fs hs using hf
  let U := ⋃ n, f n
  have mU : MeasurableSet U := .iUnion ms
  refine ⟨mU, hfin, hc.mem_of_tendsto (tendsto_indicatorConstLp_set (l := atTop) (ht := ms) (hμt := fs)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) ?_) (.of_forall hs)⟩
  have hsub (n) : f n ⊆ U := subset_iUnion f n
  change Tendsto (fun n => μ (f n ∆ U)) atTop (𝓝 0)
  simp_rw [symmDiff_of_le (hsub _)]
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (s := fun n => U \ f n)
    (fun n => (mU.diff (ms n)).nullMeasurableSet)
    (fun i j hij => sdiff_subset_sdiff_right (hm hij))
    ⟨0, ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)⟩
  have he : (⋂ n, U \ f n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h := mem_iInter.mp hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (h 0).1
    exact (h i).2 hi
  simpa [he, Function.comp_def] using hlim

theorem disjoint_iUnion (hc : IsClosed (V : Set (Lp ℝ 2 μ))) {f : ℕ → Set α}
    (hd : Pairwise (fun i j => Disjoint (f i) (f j))) (hf : ∀ n, HasIndicator V (f n))
    (hfin : μ (⋃ n, f n) ≠ ∞) : HasIndicator V (⋃ n, f n) := by
  let g (n : ℕ) := ⋃ i < n, f i
  have hg (n) : HasIndicator V (g n) := by
    induction n with
    | zero => simpa [g] using (empty (V := V))
    | succ n ih =>
      have he : g (n+1) = g n ∪ f n := by
        ext x
        simp [g]
        grind
      rw [he]
      apply ih.union (hf n)
      exact Set.disjoint_iUnion_left.mpr fun i => Set.disjoint_iUnion_left.mpr fun hi => hd hi.ne
  have hmono : Monotone g := fun i j hij x hx => by
    obtain ⟨k,hk,hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨k, lt_of_lt_of_le hk hij, hx⟩
  have he : (⋃ n, g n) = ⋃ n, f n := by
    ext x
    simp only [g, mem_iUnion, exists_prop]
    exact ⟨fun ⟨_,i,_,hi⟩ => ⟨i,hi⟩, fun ⟨i,hi⟩ => ⟨i+1,i,Nat.lt_succ_self i,hi⟩⟩
  rw [← he] at hfin ⊢
  exact iUnion hc hmono hg hfin

end HasIndicator

theorem hasIndicator_inter_of_generateFrom {V : Submodule ℝ (Lp ℝ 2 μ)}
    (hc : IsClosed (V : Set (Lp ℝ 2 μ))) {G : Set (Set α)} (hG : IsPiSystem G)
    {B : Set α} (hb : HasIndicator V B) (hg : ∀ s ∈ G, HasIndicator V (B ∩ s))
    {s : Set α} (hs : MeasurableSet[MeasurableSpace.generateFrom G] s) :
    HasIndicator V (B ∩ s) := by
  induction s, hs using MeasurableSpace.induction_on_inter rfl hG with
  | empty => simpa using (HasIndicator.empty (V := V))
  | basic t ht => exact hg t ht
  | compl t _ ih =>
    have he : B ∩ tᶜ = B \ (B ∩ t) := by ext; simp
    rw [he]
    exact hb.diff ih inter_subset_left
  | iUnion f hd _ ih =>
    rw [inter_iUnion]
    refine HasIndicator.disjoint_iUnion hc ?_ ih ?_
    · exact fun i j hij => (hd hij).mono inter_subset_right inter_subset_right
    · exact ne_top_of_le_ne_top hb.choose_spec.choose (measure_mono (iUnion_subset fun _ => inter_subset_left))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ≥0 mΩ}

theorem hasIndicator_block {B : Set (ℝ × Ω × ℝ)} (hB : B ∈ predictableBlocks F) :
    HasIndicator (elementarySubspace P F).topologicalClosure B := by
  obtain ⟨s,t,hst,A,hA,D,rfl⟩ := hB
  refine ⟨measurableSet_Ioc.prod ((F.le _ _ hA).prod D.measurable), ?_, ?_⟩
  · simp only [predictableBlock, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (measure_ne_top _ _) D.finiteVolume)
  · exact (elementarySubspace P F).le_topologicalClosure
      (predictableBlock_mem_elementary hst hA D)

theorem positiveBox_generated_indicator (n : ℕ) {s : Set (ℝ × Ω × ℝ)}
    (hs : MeasurableSet[MeasurableSpace.generateFrom (predictableBlocks F)] s) :
    HasIndicator (elementarySubspace P F).topologicalClosure (positiveBox Ω n ∩ s) := by
  have hb := positiveBox_mem_blocks F n
  apply hasIndicator_inter_of_generateFrom (Submodule.isClosed_topologicalClosure _)
    (predictableBlocks_isPiSystem F) (hasIndicator_block hb) _ hs
  intro t ht
  rcases (positiveBox Ω n ∩ t).eq_empty_or_nonempty with he | hn
  · rw [he]
    exact HasIndicator.empty
  · exact hasIndicator_block (predictableBlocks_isPiSystem F _ hb _ ht hn)

end SheTheorem
