module
public import SheTheorem.Linear.PointNoise

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear.Point
open WeightedConvolution HilbertIntegral

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t r q : ℝ≥0} {a δ : ℝ}
    {W : WhiteNoise P F} {ε : ℝ≥0} {u : Lp ℝ 2 P} {v : FieldL2 P}
    (D : Data P F s t a) (Y : Trial P F s t a)

omit [IsProbabilityMeasure P] in
theorem spatial_real {H : SolutionField Ω} (hp : PredictableField F H) (ω : Ω) (q : ℝ)
    (hf : spatialEnergy H ω q ≠ ∞) :
    (spatialEnergy H ω q).toReal = ∫ y, H q.toNNReal ω y ^ 2 := by
  have hm : Measurable (fun y => H q.toNNReal ω y) :=
    (measurable_field hp).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id'))
  have hh := (hm.pow_const 2).eNorm
  rw [spatialEnergy,← integral_toReal hh.aemeasurable (ae_lt_top hh hf)]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (sq_nonneg _),ENNReal.toReal_ofReal (sq_nonneg _)]

omit [IsProbabilityMeasure P] in
theorem energy_zero (L : Probe a) (ε : ℝ≥0) (ω : Ω) :
    pathEnergy (kernel D Y L ε) s ω = 0 := by
  unfold pathEnergy
  have he : (fun q => spatialEnergy (kernel D Y L ε) ω q) =ᵐ[clock 0 s] fun _ => 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    have ho : q.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.mpr hq.2
    have hh : q.toNNReal ∉ Ioc s t := fun h => ho.not_gt h.1
    rw [← kernel_window D Y L ε]
    simp [spatialEnergy,timeWindow,hh]
  simpa [clock] using lintegral_congr_ae he

theorem energy_paths (L : Probe a) (ε : ℝ≥0) :
    ∀ᵐ ω ∂P, Continuous (fun q => realEnergy (kernel D Y L ε) q ω) ∧
      Monotone (fun q => realEnergy (kernel D Y L ε) q ω) ∧
      ∀ r ≥ s, realEnergy (kernel D Y L ε) r ω =
        ∫ q, ∫ y, kernel D Y L ε q.toNNReal ω y ^ 2 ∂volume ∂clock s r := by
  have h := kernel_pred D Y L ε
  have hL : LocallySquareIntegrable P (kernel D Y L ε) := by
    intro q
    exact (ae_lt_top ((h.measurable_pathEnergy q).mono (F.le q) le_rfl)
      (pathEnergy_finite h (kernel_mem D Y L ε) q)).mono fun _ hw => hw.ne
  filter_upwards [realEnergy_regular h hL] with ω hw
  refine ⟨hw.2.2,hw.2.1,fun r hr => ?_⟩
  have he := pathEnergy_split (kernel D Y L ε) hr ω
  rw [energy_zero,zero_add] at he
  have hf := hw.1 r
  rw [he] at hf
  have hm := h.measurable_spatialEnergy ω
  have hn : ∀ᵐ q ∂clock s r, spatialEnergy (kernel D Y L ε) ω q < ∞ := ae_lt_top hm hf
  rw [realEnergy,he,windowEnergy,← integral_toReal hm.aemeasurable hn]
  exact integral_congr_ae (hn.mono fun q hq => spatial_real h ω q hq.ne)

omit [IsProbabilityMeasure P] in
/-- Before smoothing in x the Itô correction has the sharp constant p_(2ε)(0). -/
theorem raw_energy (ε : ℝ≥0) (he : 0 < ε) (q : ℝ≥0) (ω : Ω) (z : ℝ) :
    (∫ y, (D.β.field q ω z * Y.field q ω z * heatKernel ε (z-y))^2) =
      (D.β.field q ω z * Y.field q ω z)^2 * heatKernel (2 * ε) 0 := by
  simp_rw [mul_pow,integral_const_mul,integral_sq_heatKernel_sub (show (0:ℝ) < ε from he)]

end SheTheorem.Linear.Point
