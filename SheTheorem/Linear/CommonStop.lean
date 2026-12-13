module
public import SheTheorem.Moments.DoubleStop
public import SheTheorem.Linear.Stopped


@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear
open WeightedConvolution

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}
    {τ : Ω → WithTop ℝ≥0} {T s t r : ℝ≥0} {b σ : Coefficient} {κ : PositiveExponent}
    {n a γ : ℝ} {C L K d m₀ : ℝ≥0}

open TopologicalSpace Moments

namespace Localization

variable {u v : SolutionField Ω} {f g : CTem}

theorem coord_le (f : CTem) (κ : PositiveExponent) (x : ℝ) :
    temWeight κ x * |f x| ≤ ‖f.weighted κ‖ := by
  simpa only [CTem.weighted_apply, Real.norm_eq_abs,abs_mul,temWeight,
    abs_of_pos (exp_pos _)] using (f.weighted κ).norm_coe_le_norm x

theorem dense_norm (f : CTem) (κ : PositiveExponent) :
    ‖f.weighted κ‖ = ⨆ i : ℕ, temWeight κ (denseSeq ℝ i) * |f (denseSeq ℝ i)| := by
  have ub := coord_le f κ
  let z (x : ℝ) := temWeight κ x * |f x|
  have hb : BddAbove (range (fun i => z (denseSeq ℝ i))) := by
    refine ⟨‖f.weighted κ‖,?_⟩
    rintro _ ⟨i,rfl⟩
    exact ub _
  refine le_antisymm ?_ (ciSup_le fun _ => ub _)
  rw [CTem.weighted_norm]
  apply ciSup_le
  intro x
  have hc : Continuous z :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
      f.toContinuousMap.continuous.abs
  exact (denseRange_denseSeq ℝ).induction_on x
    (isClosed_le hc continuous_const) (fun i => le_ciSup hb i)

omit [IsProbabilityMeasure P] [F.IsRightContinuous] in
/-- Resolve the exceptional set once per sample, then recover adaptation
from countably many spatial observations and completeness. -/
theorem norm_process (hu : PredictableField F u) (hp : TemperedPaths P u)
    (κ : PositiveExponent) :
    ∃ X : ℝ≥0 → Ω → ℝ, StronglyAdapted F X ∧ (∀ ω, Continuous (fun t => X t ω)) ∧
      ∀ᵐ ω ∂P, ∃ w : ℝ≥0 → CTem, (∀ t x, u t ω x = w t x) ∧
        ∀ t, X t ω = ‖(w t).weighted κ‖ := by
  classical
  let good (ω : Ω) := ∃ w : ℝ≥0 → CTem, Continuous w ∧ ∀ t x, u t ω x = w t x
  let X (t : ℝ≥0) (ω : Ω) := if h : good ω then ‖(h.choose t).weighted κ‖ else 0
  refine ⟨X,?_,?_,?_⟩
  · intro t
    let Z (ω : Ω) := ⨆ i : ℕ, temWeight κ (denseSeq ℝ i) * |u t ω (denseSeq ℝ i)|
    have hm : Measurable[F t] Z := by
      let : MeasurableSpace Ω := F t
      apply Measurable.iSup
      intro i
      have he : Measurable (fun ω => u t ω (denseSeq ℝ i)) :=
        (hu.measurable_section t).comp (measurable_id.prodMk measurable_const)
      exact measurable_const.mul (continuous_abs.measurable.comp he)
    apply Measurable.stronglyMeasurable
    intro S hS
    apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hm hS)
    filter_upwards [hp] with ω hw
    change good ω at hw
    change X t ω ∈ S ↔ Z ω ∈ S
    simp only [X,dite_eq_left hw,Z,hw.choose_spec.2,dense_norm]
  · intro ω
    by_cases h : good ω
    · simpa only [X,dite_eq_left h] using
        (CTem.continuous_iff_weighted.mp h.choose_spec.1 κ).norm
    simp only [X,dite_eq_right h]; exact continuous_const
  filter_upwards [hp] with ω hw
  change good ω at hw
  exact ⟨hw.choose,hw.choose_spec.2,fun t => by simp only [X,dite_eq_left hw]⟩

def level (f g : CTem) (κ : PositiveExponent) (i : ℕ) :=
  (⌈max ‖f.weighted κ‖ ‖g.weighted κ‖⌉₊:ℝ) + 1 + (i:ℝ)

omit [IsProbabilityMeasure P] in
theorem stopped_control {X : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous (fun t => X t ω))
    (hx : ∀ᵐ ω ∂P, ∃ w : ℝ≥0 → CTem, (∀ t x, u t ω x = w t x) ∧
      ∀ t, X t ω = ‖(w t).weighted κ‖)
    (hu : HasInitialValue (ae P) u 0 f)
    (hn : ‖f.weighted κ‖ ≤ n) (hτ : τ ≤ firstLevel X n) :
    ∀ᵐ ω ∂P, ∀ q ≤ T, ∀ y, temWeight κ y * |stoppedProcess u τ q ω y| ≤ n := by
  filter_upwards [hx,hu] with ω hw hi q _ y
  obtain ⟨w,hw,he⟩ := hw
  let z := cutTime τ q ω
  change temWeight κ y * |u z ω y| ≤ n
  rcases (show 0 ≤ z from bot_le).eq_or_lt with h|h
  · rw [← h,hi]
    exact (coord_le _ _ _).trans hn
  rw [hw]
  refine (coord_le _ _ _).trans ?_
  rw [← he]
  refine (le_abs_self _).trans ?_
  have hsub : Iio z ⊆ {r | |X r ω| ≤ n} := by
    intro r hr
    have hh := ((lt_cutTime_iff r).mp hr).2.trans_le (hτ ω)
    exact le_of_not_ge (fun hn' => hh.not_ge (sInf_le ⟨r,rfl,hn'⟩))
  apply (isClosed_le (hc ω).abs continuous_const).closure_subset (closure_mono hsub ?_)
  rw [closure_Iio' (show (Iio z).Nonempty from ⟨0,h⟩)]
  exact le_rfl

/-- Joint stopping at the first crossing by either solution, capped by T.
On a single full-measure event the stops eventually equal T. -/
theorem common (hu : WeakSolution W b σ f u) (hv : WeakSolution W b σ g v)
    (κ : PositiveExponent) (T : ℝ≥0) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0,
      (∀ᵐ ω ∂P, ∀ᶠ i in atTop, τ i ω = T) ∧
      ∀ i, IsStoppingTime F (τ i) ∧ (∀ᵐ ω ∂P, τ i ω ≤ T) ∧
        (∀ᵐ ω ∂P, ∀ q ≤ T, ∀ y, temWeight κ y * |stoppedProcess u (τ i) q ω y| ≤ level f g κ i) ∧
        (∀ᵐ ω ∂P, ∀ q ≤ T, ∀ y, temWeight κ y * |stoppedProcess v (τ i) q ω y| ≤ level f g κ i) := by
  obtain ⟨X,hX,hc,hx⟩ := norm_process hu.predictable hu.paths κ
  obtain ⟨Y,hY,hd,hy⟩ := norm_process hv.predictable hv.paths κ
  let τ (i : ℕ) (ω : Ω) := min (min (firstLevel X (level f g κ i) ω)
    (firstLevel Y (level f g κ i) ω)) (T : WithTop ℝ≥0)
  refine ⟨τ,?_,fun i => ⟨((stopLevel hX hc _).min (stopLevel hY hd _)).min_const T,
    ae_of_all _ fun _ => min_le_right _ _,?_,?_⟩⟩
  · filter_upwards [] with ω
    obtain ⟨_,_,_,hx'⟩ := attained hc ω T
    obtain ⟨_,_,_,hy'⟩ := attained hd ω T
    have hlim : Tendsto (level f g κ) atTop atTop :=
      tendsto_atTop_mono (fun i => show (i:ℝ) ≤ level f g κ i from
        le_add_of_nonneg_left (by positivity)) tendsto_natCast_atTop_atTop
    filter_upwards [hlim.eventually (eventually_gt_atTop (maximal X T ω)),
      hlim.eventually (eventually_gt_atTop (maximal Y T ω))] with i hi hj
    apply min_eq_right
    refine le_min (not_lt.mp ?_) (not_lt.mp ?_)
    · rw [firstLevel_lt]
      rintro ⟨r,hr,h⟩
      exact hi.not_ge (h.trans (hx' r hr.le))
    rw [firstLevel_lt]
    rintro ⟨r,hr,h⟩
    exact hj.not_ge (h.trans (hy' r hr.le))
  · exact stopped_control (n := level f g κ i) hc hx hu.initial (by
      unfold level
      exact ((le_max_left _ _).trans (Nat.le_ceil _)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))))
      (fun _ => (min_le_left ..).trans (min_le_left ..))
  exact stopped_control (n := level f g κ i) hd hy hv.initial (by
    unfold level
    exact ((le_max_right _ _).trans (Nat.le_ceil _)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))))
    (fun _ => (min_le_left ..).trans (min_le_right ..))

end Localization
end SheTheorem.Linear
