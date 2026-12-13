module
public import SheTheorem.Linear.PositiveEstimate
public import SheTheorem.Linear.PositiveGronwall

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear.Ito
open WeightedConvolution HilbertIntegral Point

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a : ℝ} {δ ε : ℝ≥0}
    {D : Data P F s t a} {Y : Trial P F s t a} {W : WhiteNoise P F}


theorem nonnegative_of_zero {z : ℝ} (h : ψ z = 0) : 0 ≤ z := by
  by_contra! hz
  have hn : 0 < neg z := lt_of_lt_of_le (neg_pos.mpr hz) (le_max_left _ _)
  exact (show 0 < ψ z by unfold ψ; positivity).ne h.symm

theorem cone (Y : Trial P F s t a) (ha : 0 < a) (hr : r ∈ Ioc s t)
    (h : penalty Y r = 0) : 0 ≤ Y.state r := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial ha
  rw [penalty,Real.toNNReal_coe] at h
  have he := (integral_eq_zero_iff_of_nonneg (fun z => ψ_pos _)
    (ψ_int ((at_mem Y hr).integrable (by norm_num)))).mp h
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [Measure.ae_ae_of_ae_prod he,Y.repr r hr] with ω hw hz
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [hw,hz] with x hx hk
  rw [hk]
  exact nonnegative_of_zero hx

variable [F.IsComplete P] [F.IsRightContinuous]

theorem penalty_zero (hp : D.Nonnegative) (W : WhiteNoise P F) (he : 0 < ε)
    (hr : r ∈ Ioc s t) : penalty (Smooth.solution W ε D) r = 0 := by
  let Z := Smooth.solution W ε D
  have hC : 0 ≤ a^2 / 2 + factor D ε :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) (heatKernel_nonneg _ _))
  refine gronwall s.property hC (penalty_integral Z D.positive le_rfl).1
    (fun q => integral_nonneg fun _ => ψ_pos _) ?_ r hr
  intro q hq
  have h := estimate hp W he (clock_mem hq)
  simp only [clock,Real.coe_toNNReal q (s.property.trans hq.1.le)] at h
  exact h

end SheTheorem.Linear.Ito

namespace SheTheorem.Linear
open WeightedConvolution Point
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a : ℝ} {δ ε : ℝ≥0}
    {D : Data P F s t a} {Y : Trial P F s t a} {W : WhiteNoise P F}


variable [F.IsComplete P] [F.IsRightContinuous]

/-- Lemma 2.18. Sign of the multiplier is unrestricted. -/
theorem Smooth.solution_nonnegative (hp : D.Nonnegative) (W : WhiteNoise P F)
    (he : 0 < ε) (hr : r ∈ Icc s t) : 0 ≤ (Smooth.solution W ε D).state r := by
  rcases hr.1.eq_or_lt with h|h
  · subst r
    rw [Smooth.solution_initial W ε D hr.2]
    exact hp.1
  exact Ito.cone _ D.positive ⟨h,hr.2⟩ (Ito.penalty_zero hp W he ⟨h,hr.2⟩)

/-- Proposition 2.8(i), after the noise smoothing limit (27). -/
theorem solution_nonnegative (hp : D.Nonnegative) (W : WhiteNoise P F)
    (hr : r ∈ Icc s t) : 0 ≤ (solution W D).state r := by
  obtain ⟨d,_,hd,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ≥0)
  exact nonnegative_limit ((Smooth.solution_limit W D hr).comp ht)
    (Eventually.of_forall fun n => Smooth.solution_nonnegative hp W (hd n) hr)

/-- Both signs are compared to the absolute-data solution, on the same W. -/
theorem solution_domination (W : WhiteNoise P F) (D : Data P F s t a)
    (hr : r ∈ Icc s t) : |(solution W D).state r| ≤ (solution W D.absolute).state r := by
  obtain ⟨h₁,h₂⟩ := signed_solutions W D
  have hm := solution_nonnegative D.signed_nonnegative.1 W hr
  have hp := solution_nonnegative D.signed_nonnegative.2 W hr
  rw [← solution_unique W _ h₁ r hr] at hm
  rw [← solution_unique W _ h₂ r hr,Trial.plus_state] at hp
  apply sup_le
  · exact sub_nonneg.mp hm
  · apply neg_le_iff_add_nonneg.mpr
    exact hp

end SheTheorem.Linear
