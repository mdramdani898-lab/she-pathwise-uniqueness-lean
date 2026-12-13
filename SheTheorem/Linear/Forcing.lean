module
public import SheTheorem.Linear.NoiseVersion

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear
open WeightedConvolution HilbertIntegral

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a : ℝ} (D : Data P F s t a)

private theorem natPast {f : Ω → ℕ} (h : Measurable[F s] f) :
    Measurable[F.predictable] (fun p : ℝ≥0 × Ω => if s < p.1 then f p.2 else 0) := by
  intro A hA
  have ha := measurableSet_predictable_Ioi_prod (𝓕 := F) (i := s) (h hA)
  have hb := measurableSet_predictable_Ioi_prod (𝓕 := F) (i := s) MeasurableSet.univ
  by_cases h0 : 0 ∈ A
  · convert ha.union hb.compl using 1
    ext p
    by_cases ht : s < p.1 <;> simp [ht,h0]
  · convert ha using 1
    ext p
    by_cases ht : s < p.1 <;> simp [ht,h0]

/-- An arbitrary F_s-measurable initial Hilbert class can be read as a
predictable field strictly after s. No evaluation functional on L² is used. -/
theorem Data.initial_field :
    ∃ H : SolutionField Ω, PredictableField F H ∧ ∀ r > s, Represents D.initial (H r) := by
  let X := D.past.mk _
  have hx : StronglyMeasurable[F s] X := D.past.stronglyMeasurable_mk
  let : Nonempty Ω := ⟨(Eventually.of_forall (f := ae P) (fun _ => trivial)).exists.choose⟩
  obtain ⟨p,k,hk,hd⟩ := @dictionary Ω _ (F s) _ _ X hx
  let j (n : ℕ) (z : ℝ≥0 × Ω) := if s < z.1 then k n z.2 else 0
  let H : SolutionField Ω := fun q ω x => limsup (fun n => X (p (j n (q,ω))) x) atTop
  refine ⟨H,?_,?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have h (n) : Measurable (j n) := natPast (hk n)
    have hm : Measurable (fun z : ℝ × ℕ => X (p z.2) z.1) :=
      measurable_from_prod_countable_left fun i => (Lp.stronglyMeasurable (X (p i))).measurable
    exact Measurable.limsup fun n => hm.comp
      (measurable_snd.prodMk ((h n).comp measurable_fst))
  intro q hq
  filter_upwards [D.past.ae_eq_mk] with ω he
  rw [he]
  apply scalar_limit (V := fun n => X (p (j n (q,ω))))
    (f := fun n x => X (p (j n (q,ω))) x) _ (fun _ => EventuallyEq.rfl)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ summable_geometric_two
  intro n
  simpa only [j,ite_eq_left hq,dist_eq_norm,X] using (hd n ω).le

theorem Data.initial_version :
    ∃ H : SolutionField Ω, PredictableField F H ∧ ∀ r > s,
      Represents (evolve P D.positive.le (r-s) D.initial) (H r) := by
  obtain ⟨H,hH,he⟩ := D.initial_field
  refine ⟨fun r ω => heatAverage (H r ω) (r-s : ℝ≥0),?_,
    fun r hr => (he r hr).evolve D.positive.le (r-s)⟩
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun z : ℝ≥0 × Ω => z.1) := Picard.predictable_time
  have hb : Measurable (fun z : ℝ≥0 × Ω => √((z.1-s : ℝ≥0) : ℝ)) :=
    continuous_sqrt.measurable.comp (NNReal.continuous_coe.measurable.comp (ht.sub measurable_const))
  have hm : Measurable (fun z : ((ℝ≥0 × Ω) × ℝ) × ℝ => heatKernel 1 z.2 *
      H z.1.1.1 z.1.1.2 (z.1.2 - √((z.1.1.1-s : ℝ≥0) : ℝ) * z.2)) :=
    ((continuous_heatKernel zero_lt_one).measurable.comp measurable_snd).mul
      (hH.comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub
        ((hb.comp measurable_fst.fst).mul measurable_snd))))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem predictable_drift {G : SolutionField Ω} (hp : PredictableField F G) (s : ℝ≥0) :
    PredictableField F (pointDrift G s) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let Z := ((ℝ≥0 × Ω) × ℝ) × ℝ
  have ht : Measurable (fun z : Z => (z.1.1.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp ((Picard.predictable_time (F := F)).comp measurable_fst.fst)
  have hb := continuous_sqrt.measurable.comp (ht.sub measurable_snd)
  have hm : Measurable (fun z : Z × ℝ => heatKernel 1 z.2 *
      G (min z.1.1.1.1 z.1.2.toNNReal) z.1.1.1.2
        (z.1.1.2 - √((z.1.1.1.1:ℝ)-z.1.2)*z.2)) :=
    ((continuous_heatKernel zero_lt_one).measurable.comp measurable_snd).mul
      (hp.comp (((Picard.predictable_min F).comp (measurable_fst.fst.fst.prodMk
        (measurable_real_toNNReal.comp measurable_fst.snd))).prodMk
          (measurable_fst.fst.snd.sub ((hb.comp measurable_fst).mul measurable_snd))))
  have hv : Measurable (fun z : Z => (Ioc (s:ℝ) (z.1.1.1:ℝ)).indicator
      (fun q => heatAverage (G q.toNNReal z.1.1.2) ((z.1.1.1:ℝ)-q) z.1.2) z.2) := by
    convert (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.indicator
      ((measurableSet_lt (measurable_const (a := (s:ℝ))) measurable_snd).inter
        (measurableSet_le measurable_snd ht)) using 1
    funext z
    by_cases hz : z.2 ∈ Ioc (s:ℝ) (z.1.1.1:ℝ)
    · have le := Real.toNNReal_le_iff_le_coe.mpr hz.2
      rw [indicator_of_mem hz,indicator_of_mem (show z ∈ _ from hz)]
      simp only [min_eq_right le]
      rfl
    rw [indicator_of_notMem hz,indicator_of_notMem (show z ∉ _ from hz)]
  unfold PredictableField pointDrift
  simp_rw [← integral_indicator measurableSet_Ioc]
  exact (hv.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- The original a.e. time-section assumption is sufficient. On a null set
of times, mask both representatives before applying Bochner Fubini. -/
theorem Data.drift_version (hr : r ≤ t) :
    Represents (drift D.positive.le D.rows s r) (pointDrift D.forcing s r) := by
  classical
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial D.positive
  let L := driftAt D.positive.le D.rows r
  let g (q : ℝ) (ω : Ω) := heatAverage (D.forcing q.toNNReal ω)
    ((r-q.toNNReal : ℝ≥0) : ℝ)
  have hm : Measurable (fun z : ℝ × Ω × ℝ => g z.1 z.2.1 z.2.2) := by
    have h : Measurable (fun z : (ℝ × Ω × ℝ) × ℝ => heatKernel 1 z.2 *
        D.forcing z.1.1.toNNReal z.1.2.1 (z.1.2.2 - √((r-z.1.1.toNNReal : ℝ≥0) : ℝ) * z.2)) := by
      refine ((continuous_heatKernel zero_lt_one).measurable.comp measurable_snd).mul
        ((measurable_field D.pred).comp (f := fun z : (ℝ × Ω × ℝ) × ℝ =>
          (z.1.1.toNNReal,z.1.2.1,z.1.2.2 - √((r-z.1.1.toNNReal : ℝ≥0) : ℝ) * z.2)) ?_)
      fun_prop
    exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  obtain ⟨A,hA,hAm,hv⟩ := D.repr.exists_measurable_mem
  let k (q : ℝ) (ω : Ω) (x : ℝ) := if q ∈ A then g q ω x else 0
  have hk : Measurable (fun z : ℝ × Ω × ℝ => k z.1 z.2.1 z.2.2) :=
    Measurable.ite (measurable_fst hAm) hm measurable_const
  have hrow (q : ℝ) : Rows (k q) (A.indicator L q) := by
    refine rows_of_agrees (g := k q) (hk.comp (measurable_const.prodMk measurable_id)) ?_
    by_cases hq : q ∈ A
    · rw [indicator_of_mem hq]
      simpa only [k,ite_eq_left hq,Represents,g,L,driftAt] using
        (Represents.evolve (hv q hq) D.positive.le (r-q.toNNReal))
    simp only [indicator_of_notMem hq,k,ite_eq_right hq]
    filter_upwards [Lp.coeFn_zero (Space a) 2 P] with ω hω
    rw [hω,Pi.zero_apply]
    exact Lp.coeFn_zero ℝ 2 (spatialMeasure a)
  let μ := (volume : Measure ℝ).restrict (Ioc (s:ℝ) (r:ℝ))
  have ha : ∀ᵐ q ∂μ, q ∈ A :=
    ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl (show (r:ℝ) ≤ t from hr)) le_rfl) hA
  have he : L =ᵐ[μ] A.indicator L := ha.mono fun _ h => (indicator_of_mem h L).symm
  have hi : MemLp (A.indicator L) 2 μ := (D.drift_mem hr).ae_eq he
  have hf := (Rows.integral hrow hk hi).2.agrees
  have hf' (ω : Ω) (x : ℝ) : (∫ q, k q ω x ∂μ) = pointDrift D.forcing s r ω x := by
    apply integral_congr_ae
    filter_upwards [ha,ae_restrict_mem measurableSet_Ioc] with q hq hq'
    have hq0 := s.property.trans hq'.1.le
    have hqr : q.toNNReal ≤ r := Real.toNNReal_le_iff_le_coe.mpr hq'.2
    simp only [k,ite_eq_left hq,g,NNReal.coe_sub hqr,Real.coe_toNNReal _ hq0]
  change Represents (∫ q, L q ∂μ) _
  rw [integral_congr_ae he]
  filter_upwards [hf] with ω hw
  exact hw.trans (Eventually.of_forall (hf' ω))

omit [IsProbabilityMeasure P] in
theorem evolve_bound (ha : 0 ≤ a) (hr : r ≤ t) (X : State P a) :
    ‖evolve P ha r X‖ ≤ √(exp (a^2*t/2)) * ‖X‖ := by
  have hop : ‖heatOp ha r.property‖ ≤ √(exp (a^2*(r:ℝ)/2)) :=
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  refine ((heatOp ha r.property).norm_compLp_le X).trans
    (mul_le_mul_of_nonneg_right (hop.trans (Real.sqrt_le_sqrt (exp_le_exp.mpr ?_))) (norm_nonneg _))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (sq_nonneg _)) (by norm_num)

theorem Data.forcing_bound :
    ∃ C : ℝ, ∀ r ≤ t,
      ‖evolve P D.positive.le (r-s) D.initial + drift D.positive.le D.rows s r‖ ≤ C := by
  let c := √(exp (a^2*t/2))
  let f (q : ℝ) := c * ‖D.rows q.toNNReal‖
  have hi : IntegrableOn f (Ioc (s:ℝ) (t:ℝ)) := (D.energy.integrable (by norm_num)).norm.const_mul c
  refine ⟨c * ‖D.initial‖ + ∫ q in Ioc (s:ℝ) (t:ℝ), f q,fun r hr => ?_⟩
  have hm : volume.restrict (Ioc (s:ℝ) (r:ℝ)) ≤ volume.restrict (Ioc (s:ℝ) (t:ℝ)) :=
    Measure.restrict_mono (Ioc_subset_Ioc le_rfl (show (r:ℝ) ≤ t from hr)) le_rfl
  refine (norm_add_le ..).trans (add_le_add
    (evolve_bound D.positive.le (tsub_le_self.trans hr) D.initial) ?_)
  apply (norm_integral_le_integral_norm _).trans
  refine (integral_mono ((D.drift_mem hr).integrable (by norm_num)).norm
    (hi.integrable.mono_measure hm) (fun q => evolve_bound D.positive.le (tsub_le_self.trans hr)
      (D.rows q.toNNReal))).trans ?_
  exact integral_mono_measure hm (Eventually.of_forall fun q => mul_nonneg (sqrt_nonneg _) (norm_nonneg _)) hi

end SheTheorem.Linear
