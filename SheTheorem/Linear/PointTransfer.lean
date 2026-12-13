module
public import SheTheorem.Linear.PointDual
public import SheTheorem.Linear.PointPulse
public import SheTheorem.Linear.Forcing
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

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

theorem Probe.transfer (L : Probe a) {f : ℝ → ℝ} (hm : Measurable f)
    (hf : MemLp f 2 (spatialMeasure a)) {d : ℝ} (hd : 0 ≤ d) :
    L.test (heatAverage f d) = ∫ z, f z * L.flow d z := by
  rcases hd.eq_or_lt with e|hd
  · subst d
    simp [Probe.test,mul_comm]
  let g (p : ℝ × ℝ) := L.k p.1 * (heatKernel d (p.1-p.2) * f p.2)
  have hg : Measurable g := (L.cont.measurable.comp measurable_fst).mul
    (((continuous_heatKernel hd).measurable.comp (measurable_fst.sub measurable_snd)).mul
      (hm.comp measurable_snd))
  have hi : Integrable g (volume.prod volume) := by
    rw [integrable_prod_iff hg.aestronglyMeasurable]
    constructor
    · filter_upwards [(volume_ac a).ae_le (heatAverage_L2_pos L.pos.le hd hm hf).1] with x hx
      exact hx.const_mul (L.k x)
    refine (L.integrable (heatAverage_L2 L.pos.le hd.le hm.norm hf.norm).1).norm.congr
      (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [norm_mul,heatAverage_eq_sub _ hd]
    rw [Real.norm_of_nonneg (integral_nonneg (fun z =>
      mul_nonneg (heatKernel_nonneg _ _) (norm_nonneg _))),← integral_const_mul]
    simp only [g,norm_mul,Real.norm_of_nonneg (heatKernel_nonneg _ _)]
  unfold Probe.test
  simp_rw [heatAverage_eq_sub f hd,← integral_const_mul]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [← L.on_kernel hd,Probe.test,mul_comm,← integral_mul_const]
  simp only [mul_assoc]

omit [IsProbabilityMeasure P] in
theorem test_repr {X : State P a} {g : Ω → ℝ → ℝ} (hx : Represents X g)
    (u : Lp ℝ 2 P) (L : Probe a) :
    test u L X = ∫ ω, u ω * L.test (g ω) ∂P :=
  (pair_column u _ (section_eq L hx)).symm

abbrev prodSpace (P : Measure Ω) (a : ℝ) := P.prod (spatialMeasure a)

def density (a : ℝ) (u : Lp ℝ 2 P) (g : Ω → ℝ → ℝ) (p : Ω × ℝ) :=
  u p.1 * g p.1 p.2 / stabilityWeight a p.2

theorem test_evolve {X : State P a} {g : Ω → ℝ → ℝ} (hx : Represents X g)
    (hm : Measurable (Function.uncurry g)) (u : Lp ℝ 2 P) (L : Probe a) (w : ℝ≥0)
    (hi : Integrable (fun p => density a u g p * L.flow w p.2) (prodSpace P a)) :
    test u L (evolve P L.pos.le w X) =
      ∫ p, density a u g p * L.flow w p.2 ∂prodSpace P a := by
  rw [test_repr (hx.evolve L.pos.le w),integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hx] with ω hω
  erw [L.transfer (show Measurable (g ω) from hm.comp measurable_prodMk_left) ((Lp.memLp _).ae_eq hω) w.property,
    ← integral_const_mul,spatial_integral]
  apply integral_congr_ae
  filter_upwards [] with z
  unfold density
  field_simp [(stabilityWeight_pos a z).ne']
  rfl

end SheTheorem.Linear.Point
