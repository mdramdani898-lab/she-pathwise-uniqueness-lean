module
public import SheTheorem.WeakExistence.HistoryTests
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw
open Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {Y : Ω → FieldPath}


open scoped BoundedContinuousFunction
variable {X : Ω → State} {Z : Ω → ℝ}

theorem rectangle_small (W : WhiteNoise P F) (D : SpatialCell) (s : ℝ≥0) :
    Tendsto (fun r => rv W (D.rectangle s r)) (𝓝[>] s) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hc : Continuous (fun r : ℝ≥0 => √(((r:ℝ) - s) * volume.real D.carrier)) := by fun_prop
  have hh : Tendsto (fun r : ℝ≥0 => √(((r:ℝ) - s) * volume.real D.carrier)) (𝓝[>] s) (𝓝 0) := by
    simpa using (hc.continuousWithinAt (x:=s) (s:=Ioi s)).tendsto
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have he : volume.real (D.rectangle s r).carrier = ((r:ℝ)-s)*volume.real D.carrier := by
    change volume.real (Ioc (s:ℝ) (r:ℝ) ×ˢ D.carrier) = _
    rw [Measure.volume_eq_prod,measureReal_prod_prod,
      Real.volume_real_Ioc_of_le (a:=(s:ℝ)) (b:=(r:ℝ)) (le_of_lt hr)]
  rw [← he,← rv_norm W,Real.sqrt_sq (norm_nonneg _)]

variable [P.IsComplete] (hx : Measurable X) (N : WhiteNoise P (usual P hx))

/-- Right limits enlarge the past. At a strictly later left endpoint
the completed past suffices, and the omitted rectangle tends to zero in L². -/
theorem usual_zero (hz : MemLp Z 2 P) {s t : ℝ≥0} (hst : s ≤ t) (D : SpatialCell)
    (ht : ∀ r, s ≤ r → r ≤ t → ∀ g : State →ᵇ ℝ,
      (∫ ω, g (past r (X ω)) * (Z ω * N.value (D.rectangle r t) ω) ∂P) = 0)
    {A : Set Ω} (ha : MeasurableSet[usual P hx s] A) :
    (∫ ω in A, Z ω * N.value (D.rectangle s t) ω ∂P) = 0 := by
  rcases hst.eq_or_lt with rfl|hlt
  · have he := N.rectangle_split_ae D (s:=s) le_rfl le_rfl
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae he] with ω hw
    rw [show N.value (D.rectangle s s) ω = 0 by linarith,mul_zero]
    rfl
  have mA := (usual P hx).le s A ha
  have hA := hz.indicator mA.nullMeasurableSet
  have lim := (tendsto_const_nhds (x:=hA.toLp _) (f:=𝓝[>] s)).inner (𝕜:=ℝ) (rectangle_small N D s)
  simp only [inner_rv,inner_zero_right] at lim
  refine tendsto_nhds_unique tendsto_const_nhds (lim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds hlt)] with r hr hrt
  have le : usual P hx s ≤ history P hx r := by
    rw [usual,Filtration.rightCont_eq]
    exact iInf₂_le r hr
  have hi (a b : ℝ≥0) : Integrable (fun ω => Z ω * N.value (D.rectangle a b) ω) P := hz.integrable_mul (N.secondMoment (D.rectangle a b)).1
  have h0 := past_zero ((continuous_past r).measurable.comp hx) (hi r t)
    (ht r (le_of_lt hr) hrt.le) (le A ha)
  change (∫ ω in A, Z ω * N.value (D.rectangle r t) ω ∂P) = 0 at h0
  have e : (∫ ω, A.indicator Z ω * N.value (D.rectangle s r) ω ∂P) =
      ∫ ω in A, Z ω * N.value (D.rectangle s r) ω ∂P := by
    rw [← integral_indicator mA]
    apply integral_congr_ae
    filter_upwards [] with ω
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [e,← add_zero (∫ ω in A, Z ω * N.value (D.rectangle s r) ω ∂P),
    ← h0,← integral_add (hi s r).integrableOn (hi r t).integrableOn]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (N.rectangle_split_ae D (le_of_lt hr) hrt.le)] with ω hw
  rw [hw,mul_add]

end SheTheorem.JointLaw
