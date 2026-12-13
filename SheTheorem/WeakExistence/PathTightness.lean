module
public import SheTheorem.WeakExistence.CompactPaths

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal SheTheorem.JointLaw
noncomputable section
namespace SheTheorem.Strip
open Picard

def endTime (i : Index) := ((i.1:ℝ) + 1).toNNReal

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {f : CTem}
    {Y : ℕ → Ω → FieldPath} {b σ : Coefficient} {φ : StateMollifier}

def Event (Y : ℕ → Ω → FieldPath) (f : CTem) (n : ℕ) (i : Index) (L : ℝ) : Set Ω :=
  {ω | ¬ Control (fun z => liftPlane (endTime i) f (readPath (Y n)) z ω)
    i.1 (CTem.seqExponent i.2).val L}

/-- One choice of all thresholds serves all regularization levels. -/
theorem thresholds (hv : ∀ T, FamilyAt b σ φ W f T (fun n => readPath (Y n)))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ L : Limits, (∀ i, 0 < L i) ∧ ∀ n, 0 < n → P (⋃ i, Event Y f n i (L i)) ≤ ε := by
  obtain ⟨δ,hd,hs⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' Index
  have ex (i : Index) : ∃ L : ℝ, 0 < L ∧ ∀ n, 0 < n → P (Event Y f n i L) ≤ δ i := by
    obtain ⟨A,ha⟩ := family_tail (hv (endTime i)) (CTem.seqExponent i.2)
    obtain ⟨L,hl,he⟩ := ((eventually_gt_atTop (0:ℝ)).and
      ((tileTail_zero A ((CTem.seqExponent i.2).val/2)).eventually (gt_mem_nhds (hd i)))).exists
    exact ⟨L,hl,fun n hn => (ha n hn i.1 L hl).trans he.le⟩
  choose L hl he using ex
  exact ⟨L,hl,fun n hn => (measure_iUnion_le _).trans
    ((tsum_le_tsum (fun i => he i n hn)).trans hs.le)⟩

omit m in
theorem in_compact {L : Limits} (hL : ∀ i, 0 < L i) (n : ℕ) (ω : Ω)
    (hi : ∀ x, Y n ω 0 x = f x) (hg : ω ∉ ⋃ i, Event Y f n i (L i)) :
    Y n ω ∈ range (restorePath hL f) := by
  let u (z : Plane) := Y n ω z.1.toNNReal z.2 - initial f z.1.toNNReal z.2
  have hu : u ∈ box L := by
    refine ⟨fun x => by simp [u,hi],fun i => ?_⟩
    have h : Control (fun z => liftPlane (endTime i) f (readPath (Y n)) z ω)
        i.1 (CTem.seqExponent i.2).val (L i) := by
      by_contra hbad
      exact hg (mem_iUnion.mpr ⟨i,hbad⟩)
    intro j r z y hz hy hd
    have he (p : Plane) (hp : p ∈ tile i.1 j) :
        u p = liftPlane (endTime i) f (readPath (Y n)) p ω := by
      have ht : p.1.toNNReal ≤ endTime i := Real.toNNReal_mono hp.1.2.le
      simp only [liftPlane,clamp,centered,readPath,min_eq_left ht,u]
    rw [he z hz,he y hy]
    exact h j r z y hz hy hd
  refine ⟨⟨u,hu⟩,ContinuousMap.ext fun t => CTem.ext fun x => ?_⟩
  change u (t,x) + CTem.heat t f x = Y n ω t x
  have hh : CTem.heat t f x = initial f t x := by
    by_cases ht : t = 0
    · simp [ht]
    rw [initial,ite_eq_right ht,CTem.heat_apply,heatAverage_eq_sub _ (by exact_mod_cast
      (show 0 < t from pos_of_ne_zero ht))]
  simp only [u,Real.toNNReal_coe,hh,sub_add_cancel]

/-- Lemma 2.40 at p = 10, applied to the actual regularized mild solutions.
The sequence starts at level 1. The deterministic heat orbit is restored
by a continuous map on the compact set. -/
theorem tight_paths (hv : ∀ T, FamilyAt b σ φ W f T (fun n => readPath (Y n))) :
    IsTightMeasureSet (range (fun n : ℕ => P.map (Y (n+1)))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨L,hL,hp⟩ := thresholds hv hε
  refine ⟨_,compact_paths hL f,?_⟩
  rintro _ ⟨n,rfl⟩
  let := CTem.pathPolishSpace
  have hm := measurable_path ((hv 0).predictable (n+1) (by omega))
  rw [Measure.map_apply hm (compact_paths hL f).isClosed.measurableSet.compl]
  refine le_trans (measure_mono ?_) (hp (n+1) (by omega))
  intro ω hw
  by_contra he
  exact hw (in_compact hL _ _ ((hv 0).start (n+1) (by omega) ω) he)

end SheTheorem.Strip
