module
public import SheTheorem.WeakExistence.LimitIdentification
public import SheTheorem.BackwardFubini
public import SheTheorem.BackwardWalsh

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw.Forward
open Picard WeightedConvolution HilbertIntegral

def pulse (ψ : SmoothTest) (r d x : ℝ) :=
  if d ∈ Ioc 0 r then ψ.flow (r-d) x else 0

def entry (ψ : SmoothTest) (r d x : ℝ) :=
  if d ∈ Ioc 0 r then ψ x else 0

theorem pulse_formula (ψ : SmoothTest) (T : ℝ≥0) (d x : ℝ) :
    pulse ψ T d x - entry ψ T d x =
      (1/2:ℝ) * ∫ r in Ioc (0:ℝ) T, pulse ψ.dx.dx r d x := by
  by_cases hd : d ∈ Ioc (0:ℝ) T
  · have hc (φ : SmoothTest) : Continuous (fun r => φ.flow (r-d) x) :=
      φ.continuous_flow.comp ((continuous_id'.sub continuous_const).prodMk continuous_const)
    have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hd.2
      (hc ψ).continuousOn (f':=fun r => (1/2:ℝ) * ψ.dx.dx.flow (r-d) x)
      (fun r hr => by
        simpa only [Function.comp_def,mul_one] using! (ψ.flow_dt (sub_pos.mpr hr.1) x).comp r ((hasDerivAt_id' r).sub_const d))
      ((continuous_const.mul (hc ψ.dx.dx)).intervalIntegrable d T)
    rw [intervalIntegral.integral_of_le hd.2,sub_self,SmoothTest.flow_zero,integral_const_mul] at ht
    simp only [pulse,entry,hd,ite_true,← ht]
    congr 1
    rw [← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    have hne : ∀ᵐ r : ℝ ∂volume, r ≠ d := by rw [ae_iff]; simp
    filter_upwards [hne] with r hn
    by_cases hr : r ∈ Ioc d (T:ℝ)
    · rw [indicator_of_mem hr,indicator_of_mem (show r ∈ Ioc (0:ℝ) T from
        ⟨hd.1.trans hr.1,hr.2⟩),ite_eq_left (show d ∈ Ioc 0 r from ⟨hd.1,hr.1.le⟩)]
    rw [indicator_of_notMem hr]
    by_cases hr' : r ∈ Ioc (0:ℝ) T
    · have hn' : d ∉ Ioc 0 r := fun h => hr ⟨h.2.lt_of_ne hn.symm,hr'.2⟩
      rw [indicator_of_mem hr',ite_eq_right hn']
    rw [indicator_of_notMem hr']
  · have he : (∫ r in Ioc (0:ℝ) T, pulse ψ.dx.dx r d x) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hn : d ∉ Ioc 0 r := fun h => hd ⟨h.1,h.2.trans hr.2⟩
      simp [pulse,hn]
    rw [he]; simp [pulse,entry,hd]


variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
  {d x H : α → ℝ} {T : ℝ≥0}

def weightBox (T : ℝ≥0) (d x : ℝ) := if d ∈ Ioc (0:ℝ) T then exp (-2*|x|) else 0

theorem pulse_bound (ψ : SmoothTest) (T : ℝ≥0) :
    ∃ M : ℝ, ∀ r ∈ Icc (0:ℝ) T, ∀ d x, ‖pulse ψ r d x‖ ≤ M * weightBox T d x := by
  obtain ⟨M,hM,ht⟩ := ψ.exponential_tail T (a:=2) (by norm_num)
  refine ⟨M,fun r hr d x => ?_⟩
  by_cases hd : d ∈ Ioc 0 r
  · have he : d ∈ Ioc (0:ℝ) T := ⟨hd.1,hd.2.trans hr.2⟩
    rw [pulse,weightBox,ite_eq_left hd,ite_eq_left he]
    exact ht _ ⟨sub_nonneg.mpr hd.2,(sub_le_self _ hd.1.le).trans hr.2⟩ _
  rw [pulse,ite_eq_right hd,norm_zero]
  unfold weightBox
  split <;> positivity

theorem pulse_meas (ψ : SmoothTest) (hd : Measurable d) (hx : Measurable x) {r : α → ℝ}
    (hr : Measurable r) : Measurable (fun z => pulse ψ (r z) (d z) (x z)) :=
  Measurable.ite ((measurableSet_lt measurable_const hd).inter (measurableSet_le hd hr))
    (ψ.continuous_flow.measurable.comp ((hr.sub hd).prodMk hx)) measurable_const

structure Envelope (μ : Measure α) (T : ℝ≥0) (d x H : α → ℝ) : Prop where
  date : Measurable d
  space : Measurable x
  coeff : Measurable H
  bound : Integrable (fun z => ‖H z‖ * weightBox T (d z) (x z)) μ

omit [SFinite μ] in
theorem Envelope.at_time (h : Envelope μ T d x H) (ψ : SmoothTest)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) T) :
    Integrable (fun z => H z * pulse ψ r (d z) (x z)) μ := by
  obtain ⟨M,hM⟩ := pulse_bound ψ T
  apply (h.bound.const_mul M).mono'
    (h.coeff.mul (pulse_meas ψ h.date h.space measurable_const)).aestronglyMeasurable
  filter_upwards [] with z
  rw [Pi.mul_apply,norm_mul,mul_left_comm M]
  exact mul_le_mul_of_nonneg_left (hM _ hr _ _) (norm_nonneg _)

omit [SFinite μ] in
theorem Envelope.at_entry (h : Envelope μ T d x H) (ψ : SmoothTest) :
    Integrable (fun z => H z * entry ψ T (d z) (x z)) μ := by
  obtain ⟨M,hM⟩ := pulse_bound ψ T
  have hm : Measurable (fun z => entry ψ T (d z) (x z)) :=
    Measurable.ite (h.date measurableSet_Ioc) (ψ.smooth.continuous.measurable.comp h.space)
      measurable_const
  apply (h.bound.const_mul M).mono' (h.coeff.mul hm).aestronglyMeasurable
  filter_upwards [] with z
  rw [Pi.mul_apply,norm_mul,mul_left_comm M]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  by_cases hz : d z ∈ Ioc (0:ℝ) T
  · have hs : d z ∈ Ioc 0 (d z) := ⟨hz.1,le_rfl⟩
    simpa only [pulse,entry,hz,hs,ite_true,sub_self,SmoothTest.flow_zero] using hM _ ⟨hz.1.le,hz.2⟩ (d z) (x z)
  simp [entry,weightBox,hz]

omit [SFinite μ] in
theorem Envelope.space_time (h : Envelope μ T d x H) (ψ : SmoothTest) :
    Integrable (fun p : ℝ × α => H p.2 * pulse ψ p.1 (d p.2) (x p.2))
      ((volume.restrict (Ioc (0:ℝ) T)).prod μ) := by
  obtain ⟨M,hM⟩ := pulse_bound ψ T
  have hI : IntegrableOn (fun _ : ℝ => M) (Ioc (0:ℝ) T) := integrableOn_const measure_Ioc_lt_top.ne
  apply (Integrable.mul_prod hI h.bound).mono' ((h.coeff.comp measurable_snd).mul
    (pulse_meas ψ (h.date.comp measurable_snd) (h.space.comp measurable_snd)
      measurable_fst)).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioc)] with p hp
  rw [Pi.mul_apply,norm_mul,mul_left_comm M]
  exact mul_le_mul_of_nonneg_left (hM _ ⟨hp.1.le,hp.2⟩ _ _) (norm_nonneg _)

theorem Envelope.formula (h : Envelope μ T d x H) (ψ : SmoothTest) :
    (∫ z, H z * pulse ψ T (d z) (x z) ∂μ) - (∫ z, H z * entry ψ T (d z) (x z) ∂μ) =
    (1/2:ℝ) * ∫ r in Ioc (0:ℝ) T, ∫ z, H z * pulse ψ.dx.dx r (d z) (x z) ∂μ := by
  rw [← integral_sub (h.at_time ψ (r:=T) ⟨T.property,le_rfl⟩) (h.at_entry ψ),
    integral_integral_swap (h.space_time ψ.dx.dx),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [← mul_sub,pulse_formula,integral_const_mul,mul_left_comm]

end SheTheorem.JointLaw.Forward
