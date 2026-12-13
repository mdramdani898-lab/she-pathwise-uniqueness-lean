module
public import SheTheorem.WeakExistence.PicardVersion

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard

def initial (f : CTem) (t : ℝ≥0) (x : ℝ) : ℝ :=
  if t = 0 then f x else ∫ y, heatKernel t (x-y) * f y

@[simp] theorem initial_zero (f : CTem) (x : ℝ) : initial f 0 x = f x := by simp [initial]

theorem measurable_kernel : Measurable (fun p : ℝ × ℝ => heatKernel p.1 p.2) := by
  unfold heatKernel
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
  exact (Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_fst)).inv.mul
    (Real.continuous_exp.measurable.comp ((measurable_snd.pow_const 2).neg.div
      (measurable_const.mul measurable_fst)))

theorem measurable_initial (f : CTem) :
    Measurable (fun p : ℝ≥0 × ℝ => initial f p.1 p.2) := by
  have hm : Measurable (fun p : (ℝ≥0 × ℝ) × ℝ =>
      heatKernel p.1.1 (p.1.2 - p.2) * f p.2) :=
    (measurable_kernel.comp ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
      (measurable_fst.snd.sub measurable_snd))).mul
        (f.toContinuousMap.continuous.measurable.comp measurable_snd)
  exact Measurable.ite (measurable_fst (measurableSet_singleton 0))
    (f.toContinuousMap.continuous.measurable.comp measurable_snd)
    hm.stronglyMeasurable.integral_prod_right'.measurable

theorem initial_bound (f : CTem) (T : ℝ≥0) (μ : PositiveExponent) :
    ∃ D : ℝ, ∀ q : Site T, weight 0 μ.val q * |initial f q.1 q.2| ≤ D := by
  obtain ⟨M,hM⟩ := f.bounded μ
  have h0 : 0 ≤ M := (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)).trans (hM 0)
  refine ⟨max M (2*M*Real.exp (μ.val^2*T/2)), fun q => ?_⟩
  have hw : weight 0 μ.val q = temWeight μ q.2 := by simp [weight,temWeight,neg_mul]
  rw [hw, initial]
  split
  · exact (hM q.2).trans (le_max_left _ _)
  · next hn =>
    have ht : 0 < (q.1.val : ℝ) := lt_of_le_of_ne bot_le (Ne.symm hn) (α := ℝ≥0)
    refine (f.heatKernel_bound ht μ hM q.2).2.trans (le_max_of_le_right ?_)
    have hq : (q.1.val : ℝ) ≤ T := q.1.property
    gcongr

variable {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m)

theorem initial_class (f : CTem) (T : ℝ≥0) (μ : PositiveExponent)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ U : space P F p T 0 μ.val, ∀ q : Site T,
      (fun ω => rep U q.1 ω q.2) =ᵐ[P] fun _ => initial f q.1 q.2 := by
  let H : SolutionField Ω := fun t _ x => initial f t x
  have hH : PredictableField F H := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact (measurable_initial f).comp (((predictable_time (F := F)).comp measurable_fst).prodMk
      measurable_snd)
  obtain ⟨D,hD⟩ := initial_bound f T μ
  refine exists_class hH (fun q => memLp_const (initial f q.1 q.2)) (D := D) ?_
  intro q
  have hp : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  simpa only [H, Lp.norm_toLp, eLpNorm_const _ hp (NeZero.ne P), measure_univ,
    ENNReal.one_rpow, mul_one, toReal_eNorm, Real.norm_eq_abs] using hD q

end SheTheorem.Picard
