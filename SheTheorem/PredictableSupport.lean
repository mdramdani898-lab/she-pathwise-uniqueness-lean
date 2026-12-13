module

public import SheTheorem.IntegralOperator

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace SheTheorem

variable {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m}
variable {H : ℝ≥0 → Ω → ℝ → ℝ}

/-- Embed nonnegative-time fields into the coordinate order used by FieldL2. -/
noncomputable def zeroExtendField (H : ℝ≥0 → Ω → ℝ → ℝ) (p : ℝ × Ω × ℝ) : ℝ :=
  if 0 ≤ p.1 then H p.1.toNNReal p.2.1 p.2.2 else 0

theorem predictable_le_ambient (F : Filtration ℝ≥0 m) :
    F.predictable ≤ (inferInstance : MeasurableSpace ℝ≥0).prod m :=
  measurableSpace_le_predictable_of_measurableSet
    (fun _ h => (measurableSet_singleton _).prod (F.le _ _ h))
    (fun _ _ h => measurableSet_Ioi.prod (F.le _ _ h))

theorem PredictableField.measurable_zeroExtend (h : PredictableField F H) :
    Measurable (zeroExtendField H) := by
  have htime : Measurable (fun p : ℝ × Ω × ℝ => p.1.toNNReal) :=
    measurable_real_toNNReal.comp measurable_fst
  have hp := (htime.prodMk measurable_snd.fst).mono le_rfl (predictable_le_ambient F)
  exact Measurable.ite (measurableSet_le measurable_const measurable_fst)
    (h.comp (hp.prodMk measurable_snd.snd)) measurable_const

/-- The full spatial section at time t is jointly measurable for F t and spatial Borel sets. -/
theorem PredictableField.measurable_section (h : PredictableField F H) (t : ℝ≥0) :
    @Measurable (Ω × ℝ) ℝ ((F t).prod inferInstance) _ (fun p => H t p.1 p.2) := by
  let : MeasurableSpace Ω := F t
  have hpair : Measurable (fun p : Ω × ℝ => ((⟨t, le_rfl⟩ : Iic t), p.1)) :=
    measurable_const.prodMk measurable_fst
  exact h.comp ((measurable_inclusion_predictable (𝓕 := F)).comp hpair |>.prodMk measurable_snd)

theorem fieldMeasure_timeSlice (P : Measure Ω) [SFinite P] (t : ℝ) :
    ((volume : Measure ℝ).prod (P.prod (volume : Measure ℝ)))
      ({t} ×ˢ (univ : Set (Ω × ℝ))) = 0 := by
  simp [Measure.prod_prod]

open Filter Topology

/-- Symmetric real-coordinate boxes also exhaust fields supported on nonnegative time. -/
def fieldBox (Ω : Type*) (n : ℕ) : Set (ℝ × Ω × ℝ) :=
  {p | |p.1| ≤ n ∧ |p.2.2| ≤ n}

theorem measurableSet_fieldBox (n : ℕ) : MeasurableSet (fieldBox Ω n) :=
  (measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const).inter
    (measurableSet_le (continuous_abs.measurable.comp measurable_snd.snd) measurable_const)

/-- Squared L² error of box truncation in ambient coordinates tends to zero. -/
theorem fieldBox_sqError_tendsto {μ : Measure (ℝ × Ω × ℝ)} {f : ℝ × Ω × ℝ → ℝ}
    (hf : MemLp f 2 μ) :
    Tendsto (fun n => ∫ p, ((fieldBox Ω n).indicator f p - f p)^2 ∂μ) atTop (𝓝 0) := by
  have hi := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf
  convert tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0 : ℝ))
    (F := fun n p => ((fieldBox Ω n).indicator f p - f p)^2) (fun p => f p ^ 2)
    (fun n => (((hf.indicator (measurableSet_fieldBox n).nullMeasurableSet).sub hf).aestronglyMeasurable.pow 2))
    hi ?_ ?_ using 1 <;> try simp
  · intro n
    filter_upwards [] with p
    by_cases hp : p ∈ fieldBox Ω n <;> simp [hp, sq_nonneg]
  · filter_upwards [] with p
    obtain ⟨N, hN⟩ := exists_nat_ge (max |p.1| |p.2.2|)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hb := hN.trans (Nat.cast_le.mpr hn)
    have hp : p ∈ fieldBox Ω n := ⟨(le_max_left ..).trans hb, (le_max_right ..).trans hb⟩
    simp [hp]

theorem fieldBox_toLp_tendsto {μ : Measure (ℝ × Ω × ℝ)} {f : ℝ × Ω × ℝ → ℝ}
    (hf : MemLp f 2 μ) :
    Tendsto (fun n => (hf.indicator (measurableSet_fieldBox n).nullMeasurableSet).toLp
      ((fieldBox Ω n).indicator f)) atTop (𝓝 (hf.toLp f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp (fieldBox_sqError_tendsto hf)
  simp only [Real.sqrt_zero] at hs
  apply hs.congr
  intro n
  let g := (fieldBox Ω n).indicator f
  have hg : MemLp g 2 μ := hf.indicator (measurableSet_fieldBox n).nullMeasurableSet
  have hh : ‖hg.toLp g - hf.toLp f‖ ^ 2 = ∫ p, (g p - f p)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← MemLp.toLp_sub]
    apply integral_congr_ae
    filter_upwards [(hg.sub hf).coeFn_toLp] with p hp
    simp [hp, sq]
  change √(∫ p, (g p - f p)^2 ∂μ) = _
  rw [← hh, Real.sqrt_sq (norm_nonneg _)]

end SheTheorem
