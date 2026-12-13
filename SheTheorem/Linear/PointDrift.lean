module
public import SheTheorem.Linear.PointTest

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear.Point
open WeightedConvolution HilbertIntegral

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a δ : ℝ}
    {G : SolutionField Ω} {U : ℝ≥0 → State P a}

abbrev clock (s t : ℝ≥0) := (volume : Measure ℝ).restrict (Ioc (s:ℝ) (t:ℝ))

def read (L : Probe a) (G : SolutionField Ω) (p : ℝ × Ω) :=
  L.test (G p.1.toNNReal p.2)

theorem measurable_read (L : Probe a) (hg : PredictableField F G) :
    Measurable (read L G) := by
  have hm : Measurable (fun p : (ℝ × Ω) × ℝ =>
      L.k p.2 * G p.1.1.toNNReal p.1.2 p.2) :=
    (L.cont.measurable.comp measurable_snd).mul ((measurable_B hg).comp
      ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem predictable_read (L : Probe a) (hg : PredictableField F G) :
    Measurable[F.predictable] (fun p : ℝ≥0 × Ω => L.test (G p.1 p.2)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact ((L.cont.measurable.comp measurable_snd).mul hg).stronglyMeasurable.integral_prod_right'.measurable

omit [IsProbabilityMeasure P] in
theorem section_eq (L : Probe a) {X : State P a} {g : Ω → ℝ → ℝ} (hx : Represents X g) :
    (L.eval.compLp X : Ω → ℝ) =ᵐ[P] (fun ω => L.test (g ω)) := by
  filter_upwards [hx,L.eval.coeFn_compLp X] with ω hω he
  exact he.trans (L.eval_eq _ hω)

theorem read_mem (L : Probe a) (hg : PredictableField F G)
    (hr : ∀ᵐ q ∂clock s t, Represents (U q.toNNReal) (G q.toNNReal))
    {B : ℝ → ℝ} (hb : Integrable B (clock s t))
    (hu : ∀ᵐ q ∂clock s t, ‖U q.toNNReal‖^2 ≤ B q) :
    MemLp (read L G) 2 ((clock s t).prod P) := by
  have hm := measurable_read L hg
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable,
    integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable]
  constructor
  · filter_upwards [hr] with q hq
    have h := (Lp.memLp _).ae_eq (section_eq L hq)
    exact (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h
  refine (hb.const_mul (‖L.eval‖^2)).mono'
    (hm.pow_const 2).stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [hr,hu] with q hq hB
  have he : (∫ ω, ‖read L G (q,ω)^2‖ ∂P) = ‖L.eval.compLp (U q.toNNReal)‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [section_eq L hq] with ω he
    rw [Real.norm_of_nonneg (sq_nonneg _),Real.inner_apply,he,sq]
    rfl
  rw [he,Real.norm_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (L.eval.norm_compLp_le _) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hB (sq_nonneg _)

theorem clock_mem {q : ℝ} (h : q ∈ Ioc (s:ℝ) t) : q.toNNReal ∈ Ioc s t :=
  ⟨(Real.lt_toNNReal_iff_coe_lt).mpr h.1,Real.toNNReal_le_iff_le_coe.mpr h.2⟩

variable (D : Data P F s t a) (Y : Trial P F s t a) (hd : 0 < δ) (x : ℝ)

theorem trial_mem (L : Probe a) :
    MemLp (read L Y.field) 2 ((clock s t).prod P) := by
  obtain ⟨C,hC⟩ := Y.bounded
  refine read_mem (U := Y.state) L Y.pred ?_ (integrable_const C) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    exact Y.repr _ (clock_mem hq)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
  exact hC _ (Ioc_subset_Icc_self (clock_mem hq))

theorem forcing_mem (L : Probe a) :
    MemLp (read L D.forcing) 2 ((clock s t).prod P) :=
  read_mem (U := D.rows) L D.pred D.repr
    ((memLp_two_iff_integrable_sq_norm D.energy.aestronglyMeasurable).mp D.energy)
    (Eventually.of_forall fun _ => le_rfl)

def driftDensity (D : Data P F s t a) (Y : Trial P F s t a) (hd : 0 < δ)
    (x : ℝ) (p : ℝ × Ω) :=
  (1/2 : ℝ) * read (second D.positive hd x) Y.field p + read (heat D.positive hd x) D.forcing p

theorem drift_mem : MemLp (driftDensity D Y hd x) 2 ((clock s t).prod P) :=
  ((trial_mem Y (second D.positive hd x)).const_mul (1/2 : ℝ)).add
    (forcing_mem D (heat D.positive hd x))

omit [IsProbabilityMeasure P] in
theorem drift_formula (hr : r ∈ Ioc s t) :
    ∀ᵐ ω ∂P, driftDensity D Y hd x (r,ω) =
      (1/2 : ℝ) * deriv (deriv (heatAverage (Y.field r ω) δ)) x +
      heatAverage (D.forcing r ω) δ x := by
  filter_upwards [Y.repr r hr] with ω hω
  have hm := (Lp.memLp (Y.state r ω)).ae_eq hω
  simp only [driftDensity,read,Real.toNNReal_coe,heat_eval,second_eq D.positive hd x hm]

def initial (D : Data P F s t a) (hd : 0 < δ) (x : ℝ) (ω : Ω) :=
  (heat D.positive hd x).eval (D.initial ω)

omit [IsProbabilityMeasure P] in
theorem initial_formula (ω : Ω) :
    initial D hd x ω = heatAverage (D.initial ω) δ x :=
  ((heat D.positive hd x).eval_eq _ EventuallyEq.rfl).trans (heat_eval _ _ _ _)

omit [IsProbabilityMeasure P] in
theorem initial_mem : MemLp (initial D hd x) 2 P :=
  (Lp.memLp _).ae_eq ((heat D.positive hd x).eval.coeFn_compLp' D.initial)

omit [IsProbabilityMeasure P] in
theorem initial_past : AEStronglyMeasurable[F s] (initial D hd x) P :=
  (heat D.positive hd x).eval.continuous.comp_aestronglyMeasurable D.past

end SheTheorem.Linear.Point
