module
public import SheTheorem.Linear.PointTransfer
public import SheTheorem.Linear.PointRandom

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

theorem clock_le (s : ℝ≥0) (hr : r ≤ t) : clock s r ≤ clock s t :=
  Measure.restrict_mono (Ioc_subset_Ioc le_rfl (show (r:ℝ) ≤ t from hr)) le_rfl

theorem initial_repr :
    ∃ g, Measurable (Function.uncurry g) ∧ Represents D.initial g := by
  obtain ⟨G,hp,he⟩ := D.initial_field
  refine ⟨G (s+1),?_,he _ (lt_add_one _)⟩
  exact (measurable_field hp).comp (measurable_const.prodMk measurable_id')

omit [IsProbabilityMeasure P] in
theorem start_source {g : Ω → ℝ → ℝ} (hm : Measurable (Function.uncurry g))
    (hx : Represents D.initial g) (u : Lp ℝ 2 P) (hr : s ≤ r) :
    Source (prodSpace P a) a s r (fun _ => s) Prod.snd (density a u g) := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial D.positive
  refine ⟨measurable_const,measurable_snd,
    (((Lp.stronglyMeasurable u).measurable.comp measurable_fst).mul hm).div
      ((continuous_stabilityWeight a).measurable.comp measurable_snd),
    Eventually.of_forall fun _ => ⟨le_rfl,hr⟩,?_⟩
  have h := ((Lp.memLp u).comp_fst (spatialMeasure a)).integrable_mul
    (rows_of_agrees hm hx).square
  refine h.norm.congr (Eventually.of_forall fun p => ?_)
  simp only [density,norm_div,Real.norm_of_nonneg (stabilityWeight_pos _ _).le,
    div_mul_cancel₀ _ (stabilityWeight_pos _ _).ne',Pi.mul_apply,Function.uncurry]

theorem start_response {g : Ω → ℝ → ℝ} (hm : Measurable (Function.uncurry g))
    (hx : Represents D.initial g) (u : Lp ℝ 2 P) (L : Probe a) (hq : s ≤ q) :
    test u L (evolve P D.positive.le (q-s) D.initial) =
      response (prodSpace P a) (fun _ => s) Prod.snd (density a u g) L q := by
  have hi := (start_source D hm hx u hq).at_time L le_rfl
  have h : (s:ℝ) ≤ q := hq
  simp only [pulse,ite_eq_left h,← NNReal.coe_sub hq] at hi
  rw [test_evolve hx hm u L _ hi]
  simp only [response,pulse,ite_eq_left h,NNReal.coe_sub hq]

theorem start_entry {g : Ω → ℝ → ℝ} (hm : Measurable (Function.uncurry g))
    (hx : Represents D.initial g) (u : Lp ℝ 2 P) (L : Probe a) :
    test u L D.initial = entry (prodSpace P a) Prod.snd (density a u g) L := by
  simpa [response,pulse,entry,evolve_zero] using start_response D hm hx u L (le_refl s)

abbrev base (P : Measure Ω) (a : ℝ) (s r : ℝ≥0) :=
  (clock s r).prod (prodSpace P a)

def mass (u : Lp ℝ 2 P) (p : ℝ × Ω × ℝ) :=
  density a u (D.forcing p.1.toNNReal) p.2

omit [IsProbabilityMeasure P] in
theorem force_meas :
    Measurable (fun p : ℝ × Ω × ℝ => D.forcing p.1.toNNReal p.2.1 p.2.2) :=
  (measurable_field D.pred).comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)

theorem force_mem (hr : r ≤ t) :
    MemLp (fun p : ℝ × Ω × ℝ => D.forcing p.1.toNNReal p.2.1 p.2.2) 2 (base P a s r) := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial D.positive
  have hm := force_meas D
  have hh : ∀ᵐ q ∂clock s r, Rows (D.forcing q.toNNReal) (D.rows q.toNNReal) := by
    filter_upwards [ae_mono (clock_le s hr) D.repr] with q hq
    exact rows_of_agrees (hm.comp (measurable_const.prodMk measurable_id')) hq
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable,
    integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable]
  constructor
  · filter_upwards [hh] with q hq
    exact (memLp_two_iff_integrable_sq hq.square.aestronglyMeasurable).mp hq.square
  have hi := (memLp_two_iff_integrable_sq_norm D.energy.aestronglyMeasurable).mp D.energy
  apply (hi.mono_measure (clock_le s hr)).congr
  filter_upwards [hh] with q hq
  rw [hq.norm]
  simp only [Real.norm_of_nonneg (sq_nonneg _)]

theorem force_source (u : Lp ℝ 2 P) (hr : r ≤ t) :
    Source (base P a s r) a s r Prod.fst site (mass D u) := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial D.positive
  refine ⟨measurable_fst,measurable_snd.snd,
    (((Lp.stronglyMeasurable u).measurable.comp measurable_snd.fst).mul (force_meas D)).div
      ((continuous_stabilityWeight a).measurable.comp measurable_snd.snd),?_,?_⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with p hp
    exact Ioc_subset_Icc_self hp
  have h := (((Lp.memLp u).comp_fst (spatialMeasure a)).comp_snd (clock s r)).integrable_mul
    (force_mem D hr)
  refine h.norm.congr (Eventually.of_forall fun p => ?_)
  simp only [mass,density,site,norm_div,Real.norm_of_nonneg (stabilityWeight_pos _ _).le,
    div_mul_cancel₀ _ (stabilityWeight_pos _ _).ne',Pi.mul_apply]


theorem force_entry (u : Lp ℝ 2 P) (L : Probe a) (hr : r ≤ t) :
    entry (base P a s r) site (mass D u) L =
      ∫ d, ∫ ω, u ω * read L D.forcing (d,ω) ∂P ∂clock s r := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial D.positive
  have hi := (force_source D u hr).at_entry L
  rw [entry,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with d hd
  rw [integral_prod _ hd]
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [read,Probe.test,← integral_const_mul,spatial_integral]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [mass,density,site]
  field_simp [(stabilityWeight_pos a z).ne']

theorem force_response (u : Lp ℝ 2 P) (L : Probe a) (hr : r ≤ t) (hq : q ≤ r) :
    test u L (drift D.positive.le D.rows s q) =
      response (base P a s r) Prod.fst site (mass D u) L q := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial D.positive
  have hi := (force_source D u hr).at_time L (show (q:ℝ) ≤ r from hq)
  rw [drift,← (test u L).integral_comp_comm ((D.drift_mem (hq.trans hr)).integrable
    (by norm_num)),response,integral_prod _ hi]
  have hsub := Ioc_subset_Ioc (le_refl (s:ℝ)) (show (q:ℝ) ≤ r from hq)
  have hc : clock s q = (clock s r).restrict (Ioc (s:ℝ) q) := by
    rw [clock,clock,Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr hsub]
  unfold clock at hc
  rw [hc,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae,ae_mono (clock_le s hr) D.repr,
    ae_restrict_mem measurableSet_Ioc] with d hd he hd'
  by_cases hw : d ≤ q
  · have hw' := Real.toNNReal_le_iff_le_coe.mpr hw
    rw [indicator_of_mem (show d ∈ Ioc (s:ℝ) q from ⟨hd'.1,hw⟩)]
    have hz : ((q-d.toNNReal : ℝ≥0):ℝ) = q-d := by
      rw [NNReal.coe_sub hw',Real.coe_toNNReal _ (s.property.trans hd'.1.le)]
    simp only [mass,site,pulse,ite_eq_left hw,← hz] at hd ⊢
    exact test_evolve he ((force_meas D).comp (measurable_const.prodMk measurable_id')) u L _ hd
  simp [hw,pulse]

end SheTheorem.Linear.Point
