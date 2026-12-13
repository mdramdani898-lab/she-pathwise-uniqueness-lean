module
public import SheTheorem.Linear.PointSemimartingale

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

def physical (δ x : ℝ) (p : ℝ × Ω) :=
  (1/2:ℝ) * deriv (deriv (heatAverage (Y.field p.1.toNNReal p.2) δ)) x +
    heatAverage (D.forcing p.1.toNNReal p.2) δ x

/-- The measurable full-measure condition is finiteness of the spatial square
integral. No measurability assumption on a parameterized derivative is used. -/
theorem physical_ae (hd : 0 < δ) (x : ℝ) :
    driftDensity D Y hd x =ᵐ[(clock s t).prod P] physical D Y δ x := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial D.positive
  let g (z : ℝ × Ω) := Y.field z.1.toNNReal z.2
  have hm : Measurable (Function.uncurry g) :=
    (measurable_field Y.pred).comp (((measurable_real_toNNReal.comp measurable_fst.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd)))
  let A (z : ℝ × Ω) := ∫⁻ y, ‖g z y ^ 2‖ₑ ∂spatialMeasure a
  have ha : Measurable A := (hm.pow_const 2).eNorm.lintegral_prod_right'
  have he (z) : A z < ∞ ↔ MemLp (g z) 2 (spatialMeasure a) := by
    have hz : Measurable (g z) := hm.comp (measurable_const.prodMk measurable_id')
    rw [memLp_two_iff_integrable_sq hz.aestronglyMeasurable,Integrable,
      and_iff_right (hz.pow_const 2).aestronglyMeasurable,hasFiniteIntegral_iff_eNorm]
  have hf : ∀ᵐ z ∂(clock s t).prod P, A z < ∞ := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt ha measurable_const)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    filter_upwards [Y.repr _ (clock_mem hq)] with ω hw
    exact (he (q,ω)).mpr ((Lp.memLp _).ae_eq hw)
  filter_upwards [hf] with z hz
  exact congrArg (fun v => (1/2:ℝ) * v + (heat D.positive hd x).test
    (D.forcing z.1.toNNReal z.2)) (second_eq D.positive hd x ((he z).mp hz)).symm |>.trans (by
      rw [heat_eval]; rfl)

theorem physical_mem (hd : 0 < δ) (x : ℝ) : MemLp (physical D Y δ x) 2 ((clock s t).prod P) :=
  (drift_mem D Y hd x).ae_eq (physical_ae D Y hd x)

variable {D Y} {V N : ℝ≥0 → Ω → ℝ} {x : ℝ} {hd : 0 < δ}

/-- The derivative form of (33), simultaneously on the entire closed block. -/
theorem Decomposition.equation33 (h : Decomposition D Y W ε hd x V N) :
    ∀ᵐ ω ∂P, Integrable (fun q => physical D Y δ x (q,ω)) (clock s t) ∧
      ∀ r ∈ Icc s t, V r ω = heatAverage (D.initial ω) δ x +
        (∫ q, physical D Y δ x (q,ω) ∂clock s r) + N r ω := by
  have he := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (physical_ae D Y hd x))
  filter_upwards [he,h.identity] with ω hw hh
  have eq : (fun q => driftDensity D Y hd x (q,ω)) =ᵐ[clock s t]
      fun q => physical D Y δ x (q,ω) := hw
  refine ⟨hh.1.congr eq,fun r hr => ?_⟩
  rw [hh.2.2 r hr,initial_formula D hd x,integral_congr_ae (eq.filter_mono (ae_mono (clock_le s hr.2)))]

end SheTheorem.Linear.Point
