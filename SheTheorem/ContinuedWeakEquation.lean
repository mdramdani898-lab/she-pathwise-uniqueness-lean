module
public import SheTheorem.TemperedHeatWeak

@[expose] public section
open Topology Filter MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
noncomputable section
namespace SheTheorem
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {u : SolutionField Ω} {τ : Ω → WithTop ℝ≥0} {t : ℝ≥0} {ω : Ω}
    {b σ : Coefficient} {f : CTem}

def continuedWeakDrift (τ : Ω → WithTop ℝ≥0) (b : Coefficient) (u : SolutionField Ω)
    (φ : SmoothTest) (ω : Ω) (q : ℝ) :=
  (1 / 2 : ℝ) * spacePair (heatContinuation τ u q.toNNReal ω) φ.second +
    spacePair (stopField τ (driftSlice b u) q.toNNReal ω) φ.val

private theorem le_cut_iff (s : ℝ≥0) :
    s ≤ cutTime τ t ω ↔ s ≤ t ∧ (s : WithTop ℝ≥0) ≤ τ ω := by
  have hn : min (t : WithTop ℝ≥0) (τ ω) ≠ ⊤ :=
    ((min_le_left ..).trans_lt (WithTop.coe_lt_top t)).ne
  rw [cutTime,WithTop.le_untopA_iff hn,le_min_iff,WithTop.coe_le_coe]

private theorem lag_eq {d q : ℝ≥0} (hd : d ≤ q) :
    ((q : ℝ)-d).toNNReal = q-d := by
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr (show (d:ℝ) ≤ q from hd)),NNReal.coe_sub hd]

private theorem drift_decomposition (φ : SmoothTest) (v : CTem)
    (hv : u (cutTime τ t ω) ω = v.toContinuousMap) :
    EqOn (continuedWeakDrift τ b u φ ω)
      (stoppedWeakDrift τ b u φ ω + (Ioc (cutTime τ t ω : ℝ) t).indicator
        (fun q => (1/2:ℝ) * spacePair (CTem.heat (q-cutTime τ t ω).toNNReal v) φ.second))
      (Ioc (0:ℝ) t) := by
  intro q hq
  let d := cutTime τ t ω
  have hqt : q.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hq.2
  rw [Pi.add_apply]
  by_cases h : q ≤ (d:ℝ)
  · have hqτ : (q.toNNReal : WithTop ℝ≥0) ≤ τ ω :=
      ((le_cut_iff _).mp (show q.toNNReal ≤ d from Real.toNNReal_le_iff_le_coe.mpr h)).2
    have hz : stopField τ u q.toNNReal ω = u q.toNNReal ω := by
      funext x
      rw [stopField,ite_eq_left ⟨Real.toNNReal_pos.mpr hq.1,hqτ⟩]
    rw [indicator_of_notMem (show q ∉ Ioc (d:ℝ) t from fun h' => h.not_gt h'.1),
      add_zero,continuedWeakDrift,stoppedWeakDrift,hz,heatContinuation_before u hqτ]
  · have hn : ¬ (q.toNNReal : WithTop ℝ≥0) ≤ τ ω := by
      intro hc
      exact h (Real.toNNReal_le_iff_le_coe.mp ((le_cut_iff _).mpr ⟨hqt,hc⟩))
    have hτq := (lt_of_not_ge hn).le
    have hτt := hτq.trans (WithTop.coe_le_coe.mpr hqt)
    have hc : cutTime τ q.toNNReal ω = d :=
      (cutTime_after hτq).trans (cutTime_after hτt).symm
    have hz : stopField τ u q.toNNReal ω = 0 := by
      funext x
      rw [stopField,ite_eq_right (fun h' => hn h'.2)]; rfl
    have hdq : d ≤ q.toNNReal := by
      rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ hq.1.le]
      exact (lt_of_not_ge h).le
    have he : (q-(d:ℝ)).toNNReal = q.toNNReal-d := by
      rw [← lag_eq hdq,Real.coe_toNNReal _ hq.1.le]
    have he' : heatContinuation τ u q.toNNReal ω = (CTem.heat (q-(d:ℝ)).toNNReal v).toContinuousMap := by
      rw [heatContinuation,hc,he]
      change u d ω = v.toContinuousMap at hv
      rw [hv]
      rfl
    rw [indicator_of_mem (show q ∈ Ioc (d:ℝ) t from ⟨lt_of_not_ge h,hq.2⟩),
      continuedWeakDrift,stoppedWeakDrift,hz,he']
    have hzero : spacePair 0 φ.second = 0 := by simp [spacePair]
    rw [hzero,mul_zero,zero_add,add_comm]

/-- Deterministic continuation of the heat term on one path. This uses
only the tempered slice at the cut and the integrable stopped drift. -/
theorem continued_drift_identity (φ : SmoothTest) (v : CTem)
    (hv : u (cutTime τ t ω) ω = v.toContinuousMap)
    (hi : IntegrableOn (stoppedWeakDrift τ b u φ ω) (Ioc (0:ℝ) t)) :
    IntegrableOn (continuedWeakDrift τ b u φ ω) (Ioc (0:ℝ) t) ∧
    (∫ q in Ioc (0:ℝ) t, continuedWeakDrift τ b u φ ω q) =
      (∫ q in Ioc (0:ℝ) t, stoppedWeakDrift τ b u φ ω q) +
      (spacePair (heatContinuation τ u t ω) φ.val - spacePair (stoppedProcess u τ t ω) φ.val) := by
  let d := cutTime τ t ω
  have hdt : d ≤ t := ((le_cut_iff _).mp (show d ≤ cutTime τ t ω from le_rfl)).1
  let g := fun q : ℝ => (1/2:ℝ) * spacePair (CTem.heat (q-(d:ℝ)).toNNReal v) φ.second
  obtain ⟨hg,he⟩ := v.heat_weak_interval φ (show (d:ℝ) ≤ t from hdt)
  have hgi : Integrable ((Ioc (d:ℝ) t).indicator g) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr hg
  have hdec := drift_decomposition (b := b) φ v hv
  refine ⟨(hi.add hgi.integrableOn).congr_fun hdec.symm measurableSet_Ioc,?_⟩
  erw [setIntegral_congr_fun measurableSet_Ioc hdec,
    integral_add hi.integrable hgi.integrableOn.integrable,setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc d.property le_rfl),← he,lag_eq hdt]
  change _ = _ + (spacePair (heatAverage (u d ω) ((t-d : ℝ≥0) : ℝ)) φ.val -
    spacePair (u d ω) φ.val)
  rw [show u d ω = v.toContinuousMap from hv]
  rfl

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}

/-- Lemma 2.4, fixed-test equation for the heat continuation. One event per
test works at all times. The stochastic term is the continuous local integral
of the stopped tested field, whose exact factorization is given by stop_test. -/
theorem WeakSolution.heatContinuation_equation (hu : WeakSolution W b σ f u)
    (hτ : IsStoppingTime F τ) (φ : SmoothTest) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntegrableOn (continuedWeakDrift τ b u φ ω) (Ioc (0:ℝ) t) ∧
      spacePair (heatContinuation τ u t ω) φ.val = spacePair f φ.val +
        (∫ q in Ioc (0:ℝ) t, continuedWeakDrift τ b u φ ω q) +
        localIntegral W ((hu.domain φ).predictable.stopField hτ)
          ((hu.domain φ).localL2.stop τ) t ω := by
  filter_upwards [hu.stopped_equation hτ φ,hu.paths] with ω hw hpath t
  obtain ⟨v,_,he⟩ := hpath
  obtain ⟨hi,heq⟩ := hw t
  obtain ⟨hi',hid⟩ := continued_drift_identity φ (v (cutTime τ t ω))
    (funext (he (cutTime τ t ω))) hi
  exact ⟨hi',by rw [hid,heq]; abel⟩

end SheTheorem
