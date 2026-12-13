module
public import SheTheorem.TemperedHeatFlow
public import SheTheorem.StoppedWeakEquation
public import SheTheorem.PredictableRead

@[expose] public section
open Topology Filter MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
noncomputable section
namespace SheTheorem
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {u : SolutionField Ω} {τ : Ω → WithTop ℝ≥0} {t : ℝ≥0} {ω : Ω}

/-- Finite even at an infinite stopping time. -/
def cutTime (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :=
  (min (t : WithTop ℝ≥0) (τ ω)).untopA

theorem cutTime_before (ht : (t : WithTop ℝ≥0) ≤ τ ω) : cutTime τ t ω = t := by
  exact stoppedProcess_eq_of_le (u := fun t _ => t) ht

theorem cutTime_after (ht : τ ω ≤ (t : WithTop ℝ≥0)) :
    cutTime τ t ω = (τ ω).untopA := by rw [cutTime,min_eq_right ht]

theorem continuous_cutTime (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    Continuous (fun t => cutTime τ t ω) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hn : min (t : WithTop ℝ≥0) (τ ω) ≠ ⊤ :=
    ((min_le_left ..).trans_lt (WithTop.coe_lt_top t)).ne
  exact (WithTop.tendsto_untopA hn).comp
    (WithTop.continuous_coe.continuousAt.tendsto.min tendsto_const_nhds)

theorem lt_cutTime_iff (s : ℝ≥0) :
    s < cutTime τ t ω ↔ s < t ∧ (s : WithTop ℝ≥0) < τ ω := by
  have hn : min (t : WithTop ℝ≥0) (τ ω) ≠ ⊤ :=
    ((min_le_left ..).trans_lt (WithTop.coe_lt_top t)).ne
  rw [cutTime,WithTop.lt_untopA_iff hn,lt_min_iff,WithTop.coe_lt_coe]

/-- Pullback of the predictable sigma algebra by the stopped time-sample
map. The zero generator also sees paths for which the stop is zero. -/
theorem predictable_cutTime (hτ : IsStoppingTime F τ) :
    Measurable[F.predictable,F.predictable] (fun z : ℝ≥0 × Ω => (cutTime τ z.1 z.2,z.2)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  rw [measurable_iff_comap_le,MeasurableSpace.comap_le_iff_le_map]
  apply measurableSpace_le_predictable_of_measurableSet
  · intro A hA
    change MeasurableSet {z : ℝ≥0 × Ω | (cutTime τ z.1 z.2,z.2) ∈ {⊥} ×ˢ A}
    have h₀ := measurableSet_predictable_singleton_bot_prod (𝓕 := F) hA
    have h₁ := measurableSet_predictable_Ioi_prod (𝓕 := F) (i := 0) ((hτ 0).inter hA)
    convert h₀.union h₁ using 1
    ext ⟨t,ω⟩
    have hz : cutTime τ t ω = 0 ↔ t = 0 ∨ τ ω ≤ ↑(0:ℝ≥0) := by
      rw [← nonpos_iff_eq_zero,← not_lt,lt_cutTime_iff,not_and_or,not_lt,not_lt,
        nonpos_iff_eq_zero]
    change (cutTime τ t ω = 0 ∧ ω ∈ A) ↔
      (t = 0 ∧ ω ∈ A) ∨ (0 < t ∧ τ ω ≤ ↑(0:ℝ≥0) ∧ ω ∈ A)
    rw [hz]
    rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with h|h
    · subst t; simp
    · simp [h,h.ne']
  · intro s A hA
    change MeasurableSet {z : ℝ≥0 × Ω | (cutTime τ z.1 z.2,z.2) ∈ Ioi s ×ˢ A}
    convert measurableSet_predictable_Ioi_prod (𝓕 := F) (i := s) ((hτ s).compl.inter hA) using 1
    ext ⟨t,ω⟩
    simp [lt_cutTime_iff,and_assoc]
    exact fun _ _ => not_le.symm

/-- Lemma 2.4. The zero-lag convention makes the formula exact at τ. -/
def heatContinuation (τ : Ω → WithTop ℝ≥0) (u : SolutionField Ω) : SolutionField Ω :=
  fun t ω => heatAverage (u (cutTime τ t ω) ω) ((t-cutTime τ t ω : ℝ≥0) : ℝ)

theorem heatContinuation_before (u : SolutionField Ω) (ht : (t : WithTop ℝ≥0) ≤ τ ω) :
    heatContinuation τ u t ω = u t ω := by
  funext x
  simp [heatContinuation,cutTime_before ht]

theorem heatContinuation_after (u : SolutionField Ω) (ht : τ ω ≤ (t : WithTop ℝ≥0)) :
    heatContinuation τ u t ω =
      heatAverage (u (τ ω).untopA ω) ((t-(τ ω).untopA : ℝ≥0) : ℝ) := by
  rw [heatContinuation,cutTime_after ht]

theorem heatContinuation_at_stop (u : SolutionField Ω) (h : τ ω = ↑t) :
    heatContinuation τ u t ω = u t ω :=
  heatContinuation_before u h.ge

theorem heatContinuation_initial (τ : Ω → WithTop ℝ≥0) {f : CTem}
    (h : HasInitialValue (ae P) u 0 f) :
    HasInitialValue (ae P) (heatContinuation τ u) 0 f := by
  filter_upwards [h] with ω hw
  rw [heatContinuation_before u (show (↑(0:ℝ≥0) : WithTop ℝ≥0) ≤ τ ω from bot_le)]
  exact hw

theorem TemperedPaths.heatContinuation (hu : TemperedPaths P u) (τ : Ω → WithTop ℝ≥0) :
    TemperedPaths P (SheTheorem.heatContinuation τ u) := by
  filter_upwards [hu] with ω hw
  obtain ⟨v,hv,he⟩ := hw
  have hc := continuous_cutTime τ ω
  refine ⟨fun t => CTem.heat (t-cutTime τ t ω) (v (cutTime τ t ω)),
    CTem.continuous_heat.comp ((continuous_id'.sub hc).prodMk (hv.comp hc)),?_⟩
  intro t x
  rw [SheTheorem.heatContinuation,funext (he (cutTime τ t ω))]
  rfl

/-- Predictability is exact on all samples, by integrating in the scaled
Gaussian variable after the predictable pullback. -/
theorem PredictableField.heatContinuation (hu : PredictableField F u)
    (hτ : IsStoppingTime F τ) : PredictableField F (SheTheorem.heatContinuation τ u) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let c := fun z : ℝ≥0 × Ω => (cutTime τ z.1 z.2,z.2)
  have hc : Measurable c := predictable_cutTime hτ
  have ht : Measurable (fun z : ℝ≥0 × Ω => z.1) := Picard.predictable_time
  have hs : Measurable (fun z : ℝ≥0 × Ω => cutTime τ z.1 z.2) := ht.comp hc
  have hb : Measurable (fun z : ℝ≥0 × Ω => √((z.1-cutTime τ z.1 z.2 : ℝ≥0) : ℝ)) :=
    continuous_sqrt.measurable.comp (NNReal.continuous_coe.measurable.comp (ht.sub hs))
  have hm : Measurable (fun z : ((ℝ≥0 × Ω) × ℝ) × ℝ => heatKernel 1 z.2 *
      u (cutTime τ z.1.1.1 z.1.1.2) z.1.1.2
        (z.1.2 - √((z.1.1.1-cutTime τ z.1.1.1 z.1.1.2 : ℝ≥0) : ℝ) * z.2)) :=
    ((continuous_heatKernel zero_lt_one).measurable.comp measurable_snd).mul
      (hu.comp ((hc.comp measurable_fst.fst).prodMk (measurable_fst.snd.sub
        ((hb.comp measurable_fst.fst).mul measurable_snd))))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem WeakSolution.heatContinuation_regular [IsProbabilityMeasure P]
    [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F} {b σ : Coefficient} {f : CTem}
    (hu : WeakSolution W b σ f u) (hτ : IsStoppingTime F τ) :
    PredictableField F (heatContinuation τ u) ∧
    (∀ x, Adapted F (fun t ω => heatContinuation τ u t ω x)) ∧
    TemperedPaths P (heatContinuation τ u) ∧
    HasInitialValue (ae P) (heatContinuation τ u) 0 f := by
  have hp := hu.predictable.heatContinuation hτ
  refine ⟨hp,?_,hu.paths.heatContinuation τ,heatContinuation_initial τ hu.initial⟩
  intro x t
  let : MeasurableSpace Ω := F t
  exact (hp.measurable_section t).comp (measurable_id.prodMk measurable_const)

end SheTheorem
