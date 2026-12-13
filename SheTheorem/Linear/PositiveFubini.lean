module
public import SheTheorem.Linear.PositiveDrift
public import SheTheorem.Linear.PositiveNoise

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear.Ito
open WeightedConvolution HilbertIntegral Point

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a : ℝ} {δ ε : ℝ≥0}
    {D : Data P F s t a} {Y : Trial P F s t a} {W : WhiteNoise P F}


omit [IsProbabilityMeasure P] in
theorem collapse_formula (D : Data P F s t a) (Y : Trial P F s t a) (he : 0 < ε)
    (hd : (0:ℝ) < (δ:ℝ)) (q : ℝ) (hq : q.toNNReal ∈ Ioc s t) (ω : Ω) (x : ℝ) :
    collapse (correction D Y ε δ) ((q,ω),x) =
      ψ₂ (heatAverage (Y.field q.toNNReal ω) δ x) * rate (Kδ D Y ε hd x) ω q := by
  simp only [collapse,correction,proj,integral_const_mul,rate]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with y
  rw [Kδ,kernel_formula D Y ε hd x he hq]
  unfold avg
  rw [heatAverage_eq_sub _ hd]
  rfl

variable [F.IsComplete P] [F.IsRightContinuous]

theorem weighted_identity (hp : D.Nonnegative) (W : WhiteNoise P F) (he : 0 < ε)
    (hd : (0:ℝ) < (δ:ℝ)) (hr : r ∈ Ioc s t) :
    let Z := Smooth.solution W ε D
    (∫ z, ψ (avg (Z.field r) δ z) ∂P.prod (spatialMeasure a)) =
      (∫ z, driftF D Z (δ := δ) hd z ∂joint P a s r) +
      1/2 * ∫ z, correction D Z ε δ z ∂large P a s r := by
  intro Z
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial D.positive
  obtain ⟨hi,hh⟩ := collapse_eq (correction_int D Z he δ hr.2)
  have hj := drift_int D Z hr.2 hd
  have hk := ψ_int ((avg_mem D.positive (at_m Z.pred r)
    (at_mem Z hr) δ).integrable (by norm_num))
  rw [integral_prod_symm _ hk,hh,integral_prod_symm _ hi,integral_prod_symm _ hj,
    ← integral_const_mul,← integral_add hj.integral_prod_right (hi.integral_prod_right.const_mul _)]
  apply integral_congr_ae
  filter_upwards [hi.prod_left_ae,hj.prod_left_ae] with x hx hy
  refine (positive_data_identity hp W ε hd x hr).trans ?_
  rw [integral_prod_symm _ hx,integral_prod_symm _ hy]
  congr 1
  · apply integral_congr_ae
    filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (physical_ae D Z hd x))] with ω hw
    apply integral_congr_ae
    filter_upwards [ae_mono (clock_le s hr.2) hw] with q hq
    exact congrArg (fun v => ψ₁ (heatAverage (Z.field q.toNNReal ω) δ x) * v) hq.symm
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ω
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
  exact (collapse_formula D Z he hd q ⟨(clock_mem hq).1,(clock_mem hq).2.trans hr.2⟩ ω x).symm

end SheTheorem.Linear.Ito
