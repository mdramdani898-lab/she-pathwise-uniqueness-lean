module
public import SheTheorem.WeakExistence.NoiseRead

@[expose] public section
open MeasureTheory Set Filter Topology MeasurableSpace
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw
variable {Ω Z : Type*} [m : MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {W : WhiteNoise P F} {C : Ω → Z}

def cell (n : ℕ) (q : ℚ) : SpatialCell :=
  ⟨Ico (-(n:ℝ)) (q:ℝ),measurableSet_Ico,by simp [Real.volume_Ico]⟩

def enumerate : ℕ → ℕ × ℚ := (exists_surjective_nat (ℕ × ℚ)).choose
def dictionary (i : ℕ) := cell (enumerate i).1 (enumerate i).2

theorem dictionary_covers (n : ℕ) (q : ℚ) : ∃ i, dictionary i = cell n q := by
  obtain ⟨i,hi⟩ := (exists_surjective_nat (ℕ × ℚ)).choose_spec (n,q)
  exact ⟨i,by simp [dictionary,enumerate,hi]⟩

private def times : Set (Set ℝ) := ⋃ q : ℚ, {Ioi (q:ℝ)}
private def spaces : Set (Set ℝ) := ⋃ q : ℚ, {Iio (q:ℝ)}
private def rays := image2 (· ×ˢ ·) times spaces

private theorem gen : generateFrom rays = (inferInstance : MeasurableSpace (ℝ × ℝ)) := by
  apply generateFrom_eq_prod (Real.borel_eq_generateFrom_Ioi_rat.symm)
    (Real.borel_eq_generateFrom_Iio_rat.symm)
  · refine ⟨fun n => Ioi (-(n:ℝ)),fun n => mem_iUnion.mpr ⟨-(n:ℚ),by simp⟩,?_⟩
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt (-x)
    exact mem_iUnion.mpr ⟨n,neg_lt.mp hn⟩
  · exact ⟨fun n => Iio (n:ℝ),fun n => mem_iUnion.mpr ⟨(n:ℚ),by simp⟩,
      eq_univ_of_forall fun x => mem_iUnion.mpr (exists_nat_gt x)⟩

private theorem read_box {B : Set (ℝ × ℝ)} (hb : Reads W C B)
    (hg : ∀ s ∈ rays, Reads W C (B ∩ s)) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    Reads W C (B ∩ s) := by
  have hpi : IsPiSystem rays := Real.isPiSystem_Ioi_rat.prod Real.isPiSystem_Iio_rat
  induction s, hs using MeasurableSpace.induction_on_inter gen.symm hpi with
  | empty => simpa using (Reads.empty (W:=W) (C:=C))
  | basic s h => exact hg s h
  | compl s _ ih =>
    rw [show B ∩ sᶜ = B \ (B ∩ s) by ext; simp]
    exact hb.diff ih inter_subset_left
  | iUnion f hd _ ih =>
    rw [inter_iUnion]
    refine Reads.disjointUnion (fun i j hij =>
      (hd hij).mono inter_subset_right inter_subset_right) ih ?_
    obtain ⟨A,rfl,_⟩ := hb
    exact ne_top_of_le_ne_top A.finiteVolume (measure_mono (iUnion_subset fun _ => inter_subset_left))

private theorem read_at {s t : ℝ≥0} (n : ℕ)
    (h : ∀ i (u : ℝ≥0), s ≤ u → u ≤ t → Reads W C ((dictionary i).rectangle u t).carrier)
    (A : NoiseSet) :
    Reads W C (((cell n n).rectangle s t).carrier ∩ A.carrier) := by
  have hr (q : ℚ) (u : ℝ≥0) (hu : s ≤ u) : Reads W C ((cell n q).rectangle u t).carrier := by
    by_cases ht : u ≤ t
    · obtain ⟨i,hi⟩ := dictionary_covers n q
      rw [← hi]
      exact h i u hu ht
    · have he : ((cell n q).rectangle u t).carrier = ∅ := by
        simp [SpatialCell.rectangle,Ioc_eq_empty_of_le (show (t:ℝ) ≤ u from (not_le.mp ht).le)]
      rw [he]
      exact Reads.empty
  apply read_box (hr n s le_rfl) _ A.measurable
  rintro _ ⟨a,ha,b,hb,rfl⟩
  obtain ⟨r,hr'⟩ := mem_iUnion.mp ha
  obtain ⟨q,hq⟩ := mem_iUnion.mp hb
  obtain rfl := mem_singleton_iff.mp hr'
  obtain rfl := mem_singleton_iff.mp hq
  convert hr (min (n:ℚ) q) (max s (r:ℝ).toNNReal) (le_max_left ..) using 1
  ext p
  simp only [SpatialCell.rectangle,cell,mem_inter_iff,mem_prod,mem_Ioc,mem_Ico,mem_Ioi,mem_Iio,
    NNReal.coe_max,Real.coe_toNNReal',Rat.cast_min,max_lt_iff,lt_min_iff]
  have hpos : (s:ℝ) < p.1 → (0:ℝ) < p.1 := fun h => s.property.trans_lt h
  tauto

/-- The spatial dictionary and continuous-time increments determine every
finite Borel noise observation inside the indicated time window. -/
theorem read_window (s : ℝ≥0) (t : ℕ → ℝ≥0) (ht : Monotone t)
    (h : ∀ n i (u : ℝ≥0), s ≤ u → u ≤ t n →
      Reads W C ((dictionary i).rectangle u (t n)).carrier)
    (A : NoiseSet) (ha : ∀ p ∈ A.carrier, p.1 ≠ 0 → (s:ℝ) < p.1 ∧ ∃ n, p.1 ≤ (t n:ℝ)) :
    Reads W C A.carrier := by
  let U (n : ℕ) := ((cell n n).rectangle s (t n)).carrier ∩ A.carrier
  have eu (p : ℝ × ℝ) (n : ℕ) : p ∈ U n ↔
      (((s:ℝ) < p.1 ∧ p.1 ≤ t n) ∧ -(n:ℝ) ≤ p.2 ∧ p.2 < n) ∧ p ∈ A.carrier := by
    simp only [U,SpatialCell.rectangle,cell,mem_inter_iff,mem_prod,mem_Ioc,mem_Ico,Rat.cast_natCast]
  have hm : Monotone U := by
    intro i j hij p hp
    rw [eu] at hp ⊢
    have he : (t i:ℝ) ≤ t j := ht hij
    have hn : (i:ℝ) ≤ j := by exact_mod_cast hij
    exact ⟨⟨⟨hp.1.1.1,hp.1.1.2.trans he⟩, (neg_le_neg hn).trans hp.1.2.1,
      hp.1.2.2.trans_le hn⟩,hp.2⟩
  refine Reads.exhaust A U hm (fun n => read_at n (h n) A) (fun _ => inter_subset_right) ?_
  apply measure_mono_null (t := ({0} : Set ℝ) ×ˢ (univ : Set ℝ))
  · intro p hp
    refine ⟨?_,mem_univ _⟩
    by_contra he
    obtain ⟨hl,n,hn⟩ := ha p hp.1 he
    obtain ⟨i,hi⟩ := exists_nat_gt |p.2|
    have hi' : |p.2| < ↑(max i n) := hi.trans_le (by exact_mod_cast le_max_left i n)
    exact hp.2 (mem_iUnion.mpr ⟨max i n,(eu _ _).mpr
      ⟨⟨⟨hl,hn.trans (show (t n:ℝ) ≤ t (max i n) from ht (le_max_right ..))⟩,
        (abs_lt.mp hi').1.le,(abs_lt.mp hi').2⟩,hp.1⟩⟩)
  · rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_singleton,zero_mul]

end SheTheorem.JointLaw
