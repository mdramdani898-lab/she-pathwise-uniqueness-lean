module
public import SheTheorem.Linear.PointFlow

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear.Point
open WeightedConvolution

variable {a δ : ℝ} {s t : ℝ≥0} {α : Type*} [MeasurableSpace α]

def pulse (L : Probe a) (r d z : ℝ) := if d ≤ r then L.flow (r-d) z else 0

theorem pulse_formula (ha : 0 < a) (hd : 0 < δ) (x z : ℝ) {d : ℝ} (h : d ∈ Icc (s:ℝ) t) :
    pulse (heat ha hd x) t d z - (heat ha hd x).k z =
      (1/2:ℝ) * ∫ q in Ioc (s:ℝ) t, pulse (second ha hd x) q d z := by
  have hc (L : Probe a) : Continuous (fun r => L.flow (r-d) z) :=
    L.continuous_flow.comp ((continuous_id'.sub continuous_const).prodMk continuous_const)
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.2
    (hc (heat ha hd x)).continuousOn (f' := fun q => (1/2:ℝ) * (second ha hd x).flow (q-d) z)
    (fun q hq => by
      simpa only [Function.comp_def,mul_one] using!
        (generator ha hd x z (sub_pos.mpr hq.1)).comp q ((hasDerivAt_id' q).sub_const d))
    ((continuous_const.mul (hc (second ha hd x))).intervalIntegrable d t)
  rw [intervalIntegral.integral_of_le h.2,sub_self,Probe.flow_zero,integral_const_mul] at ht
  rw [pulse,ite_eq_left h.2,← ht]
  congr 1
  rw [← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  have hne : ∀ᵐ q : ℝ ∂volume, q ≠ d := by rw [ae_iff]; simp
  filter_upwards [hne] with q hq
  by_cases hu : q ∈ Ioc d (t:ℝ)
  · rw [indicator_of_mem hu,indicator_of_mem (Ioc_subset_Ioc h.1 le_rfl hu),
      pulse,ite_eq_left hu.1.le]
  rw [indicator_of_notMem hu]
  by_cases hv : q ∈ Ioc (s:ℝ) t
  · rw [indicator_of_mem hv,pulse,ite_eq_right
      (show ¬ d ≤ q from fun w => hu ⟨w.lt_of_ne hq.symm,hv.2⟩)]
  rw [indicator_of_notMem hv]

variable {μ : Measure α} {d y B : α → ℝ}
structure Source (μ : Measure α) (a : ℝ) (s t : ℝ≥0) (d y B : α → ℝ) : Prop where
  date : Measurable d
  pos : Measurable y
  meas : Measurable B
  valid : ∀ᵐ p ∂μ, d p ∈ Icc (s:ℝ) t
  bound : Integrable (fun p => ‖B p‖ * stabilityWeight a (y p)) μ

def response (μ : Measure α) (d y B : α → ℝ) (L : Probe a) (q : ℝ) :=
  ∫ p, B p * pulse L q (d p) (y p) ∂μ

def entry (μ : Measure α) (y B : α → ℝ) (L : Probe a) :=
  ∫ p, B p * L.k (y p) ∂μ

theorem measurable_pulse (L : Probe a) {q : α → ℝ}
    (hq : Measurable q) (hd : Measurable d) (hy : Measurable y) :
    Measurable (fun p => pulse L (q p) (d p) (y p)) :=
  Measurable.ite (measurableSet_le hd hq)
    (L.continuous_flow.measurable.comp ((hq.sub hd).prodMk hy)) measurable_const

theorem pulse_bound (L : Probe a) (t : ℝ≥0) :
    ∃ C : ℝ, ∀ q ≤ (t:ℝ), ∀ d : ℝ, 0 ≤ d → ∀ y,
      ‖pulse L q d y‖ ≤ C * stabilityWeight a y := by
  obtain ⟨C,hC,h⟩ := L.flow_bound t.property
  refine ⟨C,fun q hq d hd z => ?_⟩
  by_cases he : d ≤ q
  · rw [pulse,ite_eq_left he]
    exact h _ ⟨sub_nonneg.mpr he,(sub_le_self _ hd).trans hq⟩ z
  rw [pulse,ite_eq_right he,norm_zero]
  exact mul_nonneg hC (stabilityWeight_pos _ _).le

namespace Source
variable (h : Source μ a s t d y B) (L : Probe a)
include h
theorem at_time {q : ℝ} (hq : q ≤ t) :
    Integrable (fun p => B p * pulse L q (d p) (y p)) μ := by
  obtain ⟨C,hC⟩ := pulse_bound L t
  refine (h.bound.const_mul C).mono'
    (h.meas.mul (measurable_pulse L measurable_const h.date h.pos)).aestronglyMeasurable ?_
  filter_upwards [h.valid] with p hp
  rw [norm_mul,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hC q hq _ (s.property.trans hp.1) _) (norm_nonneg _)

theorem at_entry : Integrable (fun p => B p * L.k (y p)) μ := by
  obtain ⟨C,_,hC⟩ := L.bound
  refine (h.bound.const_mul C).mono'
    (h.meas.mul (L.cont.measurable.comp h.pos)).aestronglyMeasurable ?_
  filter_upwards [] with p
  rw [norm_mul,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

variable [SFinite μ]
omit [SFinite μ] in
theorem spacetime :
    Integrable (fun p : ℝ × α => B p.2 * pulse L p.1 (d p.2) (y p.2)) ((clock s t).prod μ) := by
  obtain ⟨C,hC⟩ := pulse_bound L t
  refine ((integrable_const (μ := clock s t) C).mul_prod h.bound).mono'
    ((h.meas.comp measurable_snd).mul (measurable_pulse L measurable_fst
      (h.date.comp measurable_snd) (h.pos.comp measurable_snd))).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
    Measure.quasiMeasurePreserving_snd.ae h.valid] with p hp he
  rw [norm_mul,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hC _ hp.2 _ (s.property.trans he.1) _) (norm_nonneg _)

theorem formula (ha : 0 < a) (hd : 0 < δ) (x : ℝ) :
    response μ d y B (heat ha hd x) t - entry μ y B (heat ha hd x) =
      (1/2:ℝ) * ∫ q, response μ d y B (second ha hd x) q ∂clock s t := by
  unfold response entry
  rw [← integral_sub (h.at_time _ le_rfl) (h.at_entry _),
    integral_integral_swap (h.spacetime _),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h.valid] with p hp
  rw [← mul_sub,pulse_formula ha hd _ _ hp,integral_const_mul,mul_left_comm]

end Source
end SheTheorem.Linear.Point
