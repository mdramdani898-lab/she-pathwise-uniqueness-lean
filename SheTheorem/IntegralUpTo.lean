module
public import SheTheorem.PredictableIntegral

@[expose] public section
open MeasureTheory Set
open scoped NNReal
noncomputable section
namespace SheTheorem
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ≥0 m} {H : ℝ≥0 → Ω → ℝ → ℝ}

/-- Restrict the native field to a deterministic half-open time interval. -/
def timeWindow (s t : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (q : ℝ≥0) (ω : Ω) (x : ℝ) :=
  if q ∈ Ioc s t then H q ω x else 0

theorem PredictableField.timeWindow (h : PredictableField F H) (s t : ℝ≥0) :
    PredictableField F (timeWindow s t H) := by
  classical
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm := measurableSet_predictable_Ioc_prod (𝓕 := F) s t (s := univ) MeasurableSet.univ
  have hs : MeasurableSet {p : (ℝ≥0 × Ω) × ℝ | p.1.1 ∈ Ioc s t} := by
    simpa [Set.preimage] using (measurable_fst (β := ℝ) hm)
  exact Measurable.ite hs h measurable_const

omit [IsProbabilityMeasure P] in
theorem timeWindow_memLp (hf : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume)))
    (s t : ℝ≥0) : MemLp (zeroExtendField (timeWindow s t H)) 2 (volume.prod (P.prod volume)) := by
  let B := {p : ℝ × Ω × ℝ | p.1.toNNReal ∈ Ioc s t}
  have hm : MeasurableSet B := (measurable_real_toNNReal.comp measurable_fst) measurableSet_Ioc
  have he : zeroExtendField (timeWindow s t H) = B.indicator (zeroExtendField H) := by
    funext p
    by_cases hq : p.1.toNNReal ∈ Ioc s t <;> simp [zeroExtendField, timeWindow, B, indicator, hq] <;> grind
  rw [he]
  exact hf.indicator hm.nullMeasurableSet

variable (W : WhiteNoise P F) (h : PredictableField F H)
variable (hf : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume)))

def integralUpTo (t : ℝ≥0) : Lp ℝ 2 P :=
  predictableIntegral W (h.timeWindow 0 t) (timeWindow_memLp hf 0 t)

@[simp] theorem integralUpTo_zero : integralUpTo W h hf 0 = 0 := by
  unfold integralUpTo predictableIntegral
  rw [← map_zero (closureIntegral W)]
  apply congrArg (closureIntegral W)
  apply Subtype.ext
  change (timeWindow_memLp hf 0 0).toLp _ = 0
  have he : zeroExtendField (timeWindow 0 0 H) = 0 := by
    funext p
    simp [zeroExtendField, timeWindow]
  simp [he]

theorem integralUpTo_sub {s t : ℝ≥0} (hst : s ≤ t) :
    integralUpTo W h hf t - integralUpTo W h hf s =
      predictableIntegral W (h.timeWindow s t) (timeWindow_memLp hf s t) := by
  unfold integralUpTo predictableIntegral
  rw [← map_sub]
  apply congrArg (closureIntegral W)
  apply Subtype.ext
  change (timeWindow_memLp hf 0 t).toLp _ - (timeWindow_memLp hf 0 s).toLp _ = _
  rw [← MemLp.toLp_sub]
  apply MemLp.toLp_congr _ (timeWindow_memLp hf s t)
  filter_upwards [] with p
  simp only [Pi.sub_apply, zeroExtendField, timeWindow, mem_Ioc]
  have hs : 0 ≤ s := bot_le
  split_ifs <;> first | (solve | ring) | grind

theorem norm_integralUpTo_sub {s t : ℝ≥0} (hst : s ≤ t) :
    ‖integralUpTo W h hf t - integralUpTo W h hf s‖ = ‖(timeWindow_memLp hf s t).toLp _‖ := by
  rw [integralUpTo_sub W h hf hst, norm_predictableIntegral]

/-- The increment variance in second-moment form, expressed by the actual truncated field. -/
theorem integralUpTo_sub_secondMoment {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ ω, ((integralUpTo W h hf t - integralUpTo W h hf s) ω)^2 ∂P) =
    ∫ p, (zeroExtendField (timeWindow s t H) p)^2 ∂(volume.prod (P.prod volume)) := by
  let X := integralUpTo W h hf t - integralUpTo W h hf s
  have hX : (∫ ω, (X ω)^2 ∂P) = ‖X‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp [sq]
  rw [hX]
  dsimp only [X]
  rw [norm_integralUpTo_sub W h hf hst, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(timeWindow_memLp hf s t).coeFn_toLp] with p hp
  simp [hp,sq]

end SheTheorem
