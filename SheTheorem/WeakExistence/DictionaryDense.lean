module
public import SheTheorem.WeakExistence.NoiseDictionary
public import SheTheorem.IndicatorClosure
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

@[expose] public section
open MeasureTheory Set MeasurableSpace
open scoped ENNReal
noncomputable section
namespace SheTheorem.JointLaw

def spatialTest (i : ℕ) : Lp ℝ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (dictionary i).measurable (dictionary i).finiteVolume (1 : ℝ)

/-- The spatial tests used by the path code span a dense subspace of L²(dx).
The proof localizes to finite intervals before using the rational ray generators. -/
theorem dictionary_dense :
    (Submodule.span ℝ (range spatialTest)).topologicalClosure = ⊤ := by
  let V := (Submodule.span ℝ (range spatialTest)).topologicalClosure
  have hc : IsClosed (V : Set (Lp ℝ 2 (volume : Measure ℝ))) :=
    Submodule.isClosed_topologicalClosure _
  have hcell (n : ℕ) (q : ℚ) : HasIndicator V (cell n q).carrier := by
    obtain ⟨i,hi⟩ := dictionary_covers n q
    rw [← hi]
    exact ⟨(dictionary i).measurable, (dictionary i).finiteVolume,
      (Submodule.span ℝ (range spatialTest)).le_topologicalClosure
        (Submodule.subset_span (mem_range_self i))⟩
  have hall (s : Set ℝ) (hs : MeasurableSet s) (hf : volume s ≠ ∞) : HasIndicator V s := by
    let u (n : ℕ) := (cell n n).carrier ∩ s
    have hu (n) : HasIndicator V (u n) := by
      apply hasIndicator_inter_of_generateFrom hc Real.isPiSystem_Iio_rat (hcell n n)
      · intro t ht
        obtain ⟨q,hq⟩ := mem_iUnion.mp ht
        rw [mem_singleton_iff.mp hq]
        have he : (cell n n).carrier ∩ Iio (q : ℝ) = (cell n (min (n : ℚ) q)).carrier := by
          ext x
          simp [cell, lt_min_iff]
        rw [he]
        exact hcell _ _
      · rw [← Real.borel_eq_generateFrom_Iio_rat]
        exact hs
    have hm : Monotone u := by
      intro i j hij x hx
      simp only [u,cell,Rat.cast_natCast,mem_inter_iff,mem_Ico] at hx ⊢
      have h : (i : ℝ) ≤ j := by exact_mod_cast hij
      exact ⟨⟨(neg_le_neg h).trans hx.1.1,hx.1.2.trans_le h⟩,hx.2⟩
    have he : (⋃ n, u n) = s := by
      refine Subset.antisymm (iUnion_subset fun _ => inter_subset_right) ?_
      intro x hx
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      exact mem_iUnion.mpr ⟨n,by simpa [u,cell,hx] using (And.intro (abs_lt.mp hn).1.le (abs_lt.mp hn).2)⟩
    rw [← he] at hf ⊢
    exact HasIndicator.iUnion hc hm hu hf
  apply eq_top_iff.mpr
  intro f _
  apply Lp.induction (by norm_num) (fun k => k ∈ V) _ _ _ f
  · intro c s hs hf
    obtain ⟨ms,fs,hV⟩ := hall s hs hf.ne
    suffices (Lp.simpleFunc.indicatorConst 2 hs hf.ne c : Lp ℝ 2 (volume : Measure ℝ)) =
        c • indicatorConstLp 2 ms fs (1 : ℝ) by rw [this]; exact V.smul_mem c hV
    rw [Lp.simpleFunc.coe_indicatorConst]
    apply Lp.ext
    filter_upwards [indicatorConstLp_coeFn (p := 2) (c := c) (hs := hs) (hμs := hf.ne),
      Lp.coeFn_smul c (indicatorConstLp 2 ms fs (1 : ℝ)),
      indicatorConstLp_coeFn (p := 2) (c := (1 : ℝ)) (hs := ms) (hμs := fs)]
      with x h1 h2 h3
    rw [h1,h2,Pi.smul_apply,h3]
    by_cases hx : x ∈ s <;> simp [hx]
  · exact fun _ _ _ _ _ ha hb => V.add_mem ha hb
  · exact hc

end SheTheorem.JointLaw
