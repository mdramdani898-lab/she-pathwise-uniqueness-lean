module
public import SheTheorem.Linear.PositiveInput

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear.Ito
open WeightedConvolution HilbertIntegral Point

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a : ℝ} {δ ε : ℝ≥0}
    {D : Data P F s t a} {Y : Trial P F s t a} {W : WhiteNoise P F}


theorem joint_swap {f : (ℝ × Ω) × ℝ → ℝ} (hi : Integrable f (joint P a s r)) :
    (∫ z, f z ∂joint P a s r) =
      ∫ x, ∫ ω, ∫ q, f ((q,ω),x) ∂clock s r ∂P ∂spatialMeasure a := by
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_left_ae] with x hx
  exact integral_prod_symm _ hx

theorem dd_mem (D : Data P F s t a) (Y : Trial P F s t a)
    (hr : r ≤ t) (hd : 0 < δ) :
    MemLp (fun z : (ℝ × Ω) × ℝ =>
      Point.read (second D.positive (show (0:ℝ) < δ from hd) z.2) Y.field z.1) 2 (joint P a s r) := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial D.positive
  have hp : (0:ℝ) < δ := hd
  obtain ⟨C,hC,h⟩ := gaussian hp
  have hy := rows_mem Y D.positive hr
  have hm := rows_m Y.pred
  let f (z : ℝ × Ω) (x : ℝ) := ‖rows Y.field z x‖
  let d : ℝ≥0 := 2*δ
  have he : (d:ℝ) = 2*(δ:ℝ) := by simp [d]
  have hm' : Measurable (fun p : ((ℝ × Ω) × ℝ) × ℝ =>
      kernelDD δ (p.1.2-p.2) * rows Y.field p.1.1 p.2) :=
    ((continuous_kernelDD hp).measurable.comp (measurable_fst.snd.sub measurable_snd)).mul
      (hm.comp (measurable_fst.fst.prodMk measurable_snd))
  refine (avg_mem (f := f) D.positive hm.norm hy.norm d).of_le_mul (c := C)
    hm'.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  have hrow := (avg_rows D.positive hm hy).choose_spec.1
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le
    hm'.stronglyMeasurable.integral_prod_right'.measurable.norm
    (measurable_const.mul (avg_meas (f := f) hm.norm d).norm))).mpr
  filter_upwards [hrow.agrees] with z hz
  have mf : Measurable (f z) := hm.norm.comp (measurable_const.prodMk measurable_id')
  have hf : MemLp (f z) 2 (spatialMeasure a) := ((Lp.memLp _).ae_eq hz).norm
  have hi := heatAverage_L2_pos D.positive.le (show 0 < 2*(δ:ℝ) by positivity) mf hf
  filter_upwards [hi.1] with x hx
  change ‖∫ y, kernelDD δ (x-y) * rows Y.field z y‖ ≤ C * ‖heatAverage (f z) d x‖
  rw [he,heatAverage_eq_sub _ (show 0 < 2*(δ:ℝ) by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) hC)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hx.const_mul _) (Eventually.of_forall fun y => ?_)
  rw [norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _).2 (norm_nonneg _)

def driftF (D : Data P F s t a) (Y : Trial P F s t a) (hd : (0:ℝ) < (δ:ℝ))
    (z : (ℝ × Ω) × ℝ) :=
  ψ₁ (avg (rows Y.field) δ z) * driftDensity D Y hd z.2 z.1

theorem drift_int (D : Data P F s t a) (Y : Trial P F s t a) (hr : r ≤ t)
    (hd : (0:ℝ) < (δ:ℝ)) : Integrable (driftF D Y (δ := δ) hd) (joint P a s r) := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial D.positive
  have hf := avg_mem D.positive (rows_m D.pred) (Ito.forcing_mem D hr) δ
  have hi : MemLp (fun z : (ℝ × Ω) × ℝ => driftDensity D Y hd z.2 z.1) 2 (joint P a s r) := by
    refine (((dd_mem D Y hr (δ := δ) hd).const_mul (1/2:ℝ)).add hf).ae_eq ?_
    filter_upwards [] with z
    simp only [Pi.add_apply,driftDensity,Point.read,heat_eval,avg,rows]
  exact (hi.integrable (by norm_num)).bdd_mul
    (cont₁.measurable.comp (avg_meas (rows_m Y.pred) δ)).aestronglyMeasurable
    (Eventually.of_forall fun _ => show ‖ψ₁ _‖ ≤ 1 from abs₁ _)

theorem drift_swap (D : Data P F s t a) (Y : Trial P F s t a) (hr : r ≤ t)
    (hd : (0:ℝ) < (δ:ℝ)) :
    (∫ z, driftF D Y (δ := δ) hd z ∂joint P a s r) =
      ∫ x, ∫ ω, driftTerm D Y δ x r ω ∂P ∂spatialMeasure a := by
  rw [joint_swap (drift_int D Y hr hd)]
  apply integral_congr_ae
  filter_upwards [] with x
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (physical_ae D Y hd x))] with ω hw
  apply integral_congr_ae
  filter_upwards [ae_mono (clock_le s hr) hw] with q hq
  exact congrArg (fun v => ψ₁ (heatAverage (Y.field q.toNNReal ω) δ x) * v) hq

theorem drift_le (hp : D.Nonnegative) (Y : Trial P F s t a) (hr : r ≤ t)
    (hd : (0:ℝ) < (δ:ℝ)) :
    (∫ z, driftF D Y (δ := δ) hd z ∂joint P a s r) ≤
      a^2/2 * ∫ z, ψ (avg (rows Y.field) δ z) ∂joint P a s r := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial D.positive
  have hi := drift_int D Y hr hd
  have hj := ψ_int ((avg_mem D.positive (rows_m Y.pred)
    (rows_mem Y D.positive hr) δ).integrable (by norm_num))
  rw [integral_prod _ hi,integral_prod _ hj,← integral_const_mul]
  rw [integral_prod _ hi.integral_prod_left,integral_prod _ (hj.integral_prod_left.const_mul _)]
  refine integral_mono_ae hi.integral_prod_left.integral_prod_left
    (hj.integral_prod_left.const_mul _).integral_prod_left ?_
  · filter_upwards [ae_mono (clock_le s hr) (weighted_drift hp Y hd),ae_restrict_mem measurableSet_Ioc,
      hi.integral_prod_left.prod_right_ae,(hj.integral_prod_left.const_mul (a^2/2)).prod_right_ae]
      with q hw hq hiq hjq
    refine integral_mono_ae hiq hjq ?_
    filter_upwards [hw,Y.repr _ (show q.toNNReal ∈ Ioc s t from
      ⟨(clock_mem hq).1,(clock_mem hq).2.trans hr⟩)] with ω he hy
    refine le_trans (le_of_eq (integral_congr_ae ?_)) he.2.2
    filter_upwards [] with x
    simp only [driftF,avg,rows,driftDensity,Point.read,heat_eval,physical,
      second_eq D.positive hd x ((Lp.memLp _).ae_eq hy)]


end SheTheorem.Linear.Ito
