module
public import SheTheorem.Linear.Block

@[expose] public section
open MeasureTheory Set Filter Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear
open WeightedConvolution HilbertIntegral
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a : ℝ}
    (W : WhiteNoise P F) (β : Multiplier F s t) (Y Z : Trial P F s t a)
    (ha : 0 < a) (hr : r ∈ Icc s t)

/-- The integrated energy of the Walsh kernel is precisely the squared
norm of the Hilbert-valued output, independent of the scalar version. -/
theorem noise_energy :
    ENNReal.ofReal (‖noise W β Y ha hr‖^2) = integrated P (β.mul Y) s r a := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial ha
  obtain ⟨V,hV⟩ := exists_version W (β.predictable Y) s
  have hi := β.finite Y ha hr
  have hx := hV.convolution_rows ha.le hi
  have hm := hV.output_measurable r
  unfold noise
  erw [hx.norm,ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq hx.square.aestronglyMeasurable).mp hx.square)
      (Eventually.of_forall fun _ => sq_nonneg _),
    lintegral_prod _ (hm.pow_const 2).ennreal_ofReal.aemeasurable]
  exact hV.output_eq ha.le hi

/-- Equation (29) for ε = 0, in extended nonnegative form. -/
theorem noise_bound :
    ENNReal.ofReal (‖noise W β Y ha hr‖^2) ≤
      ∫⁻ q in Ioo (s:ℝ) (r:ℝ), ENNReal.ofReal (lag a (r-q) *
        ((β.K:ℝ)^2 * ‖Y.state q.toNNReal‖^2)) := by
  rw [noise_energy]
  refine (integrated_le (β.predictable Y) ha.le s r).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
  rw [ENNReal.ofReal_mul (lag_nonneg _ _)]
  exact mul_le_mul_right (β.moment_le Y ha (of_lag hr.2 hq)) _

/-- Subtract the actual kernel classes before applying the Walsh isometry.
This also deals with different representatives for the two fields. -/
theorem noise_diff :
    noise W β Y ha hr - noise W β Z ha hr = noise W β (Y.diff Z) ha hr := by
  let K (V : Trial P F s t a) := heatInput W (β.predictable V) ha.le (β.finite V ha hr)
  have hk (V) : Rows (heatRows (β.mul V) s r) (K V).val :=
    heatInput_rows W (β.predictable V) ha.le (β.finite V ha hr)
  change walsh W a (K Y) - walsh W a (K Z) = walsh W a (K (Y.diff Z))
  rw [← map_sub]
  apply congrArg (walsh W a)
  apply Subtype.ext
  change (K Y).val - (K Z).val = _
  apply Lp.ext
  filter_upwards [(hk Y).agrees,(hk Z).agrees,(hk (Y.diff Z)).agrees,
    Lp.coeFn_sub (K Y).val (K Z).val] with z hy hz hd he
  rw [he,Pi.sub_apply]
  apply Lp.ext
  filter_upwards [hy,hz,hd,Lp.coeFn_sub ((K Y).val z) ((K Z).val z)] with x hy' hz' hd' he'
  rw [he',Pi.sub_apply,hy',hz',hd']
  simp only [heatRows_eq,zeroExtendField,Multiplier.mul,Trial.diff]
  split <;> ring

def step (D : Data P F s t a) (Y : Trial P F s t a) (hr : r ∈ Icc s t) : State P a :=
  evolve P D.positive.le (r-s) D.initial + drift D.positive.le D.rows s r +
    noise W D.β Y D.positive hr

/-- Equality of Hilbert classes at every fixed time in the block.
The deterministic domain is explicit to exclude undefined Bochner integrals. -/
def Solves (D : Data P F s t a) (Y : Trial P F s t a) : Prop :=
  ∀ r, ∀ hr : r ∈ Icc s t,
    IntegrableOn (driftAt D.positive.le D.rows r) (Ioc (s:ℝ) (r:ℝ)) ∧
      Y.state r = step W D Y hr

theorem step_start (D : Data P F s t a) (hs : s ≤ t) :
    step W D Y (r := s) ⟨le_rfl,hs⟩ = D.initial := by
  simp [step,drift,evolve_zero]
  exact noise_start W D.β Y D.positive hs

theorem step_sub (D : Data P F s t a) :
    step W D Y hr - step W D Z hr = noise W D.β (Y.diff Z) D.positive hr := by
  rw [step,step,add_sub_add_left_eq_sub,noise_diff]

end SheTheorem.Linear
