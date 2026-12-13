module
public import SheTheorem.Linear.Uniqueness

@[expose] public section
open MeasureTheory Set Filter Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear
open WeightedConvolution HilbertIntegral
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a : ℝ}

omit [IsProbabilityMeasure P] in
/-- A predictable section represented in the weighted Hilbert space has a
past-measurable representative there. Only the spatial measure is separable. -/
theorem past_of_represents {X : State P a} {G : SolutionField Ω}
    (hp : PredictableField F G) (hr : Represents X (G s)) :
    AEStronglyMeasurable[F s] X P := by
  have hm : Measurable (Function.uncurry (G s)) :=
    (measurable_field hp).comp (measurable_const.prodMk measurable_id)
  have hx := rows_of_agrees hm hr
  have hf : (∫⁻ ω, ∫⁻ x, ENNReal.ofReal (G s ω x ^ 2) ∂spatialMeasure a ∂P) ≠ ∞ := by
    erw [← lintegral_prod _ (hm.pow_const 2).ennreal_ofReal.aemeasurable]
    exact (lintegral_ofReal_ne_top_iff_integrable (hm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _)).mpr
        ((memLp_two_iff_integrable_sq hx.square.aestronglyMeasurable).mp hx.square)
  let : MeasurableSpace Ω := F s
  have hs : Measurable (Function.uncurry (G s)) := hp.measurable_section s
  have ht : (∫⁻ ω, ∫⁻ x, ENNReal.ofReal (G s ω x ^ 2) ∂spatialMeasure a ∂P.trim (F.le s)) ≠ ∞ := by
    erw [lintegral_trim (F.le s) (hs.pow_const 2).ennreal_ofReal.lintegral_prod_right']
    exact hf
  obtain ⟨Y,hY,he,_⟩ := spatialL2 (f := G s) hs ht
  have hy := hY.aestronglyMeasurable
  refine ⟨hy.mk _,hy.stronglyMeasurable_mk,?_⟩
  filter_upwards [hr,ae_of_ae_trim (F.le s) he,ae_of_ae_trim (F.le s) hy.ae_eq_mk]
    with ω h₁ h₂ h₃
  exact (Lp.ext (h₁.trans h₂.symm)).trans h₃

/-- The drift domain follows from the original data, even when the
weighted spatial section is only represented at almost every time. -/
theorem Data.drift_mem (D : Data P F s t a) (hr : r ≤ t) :
    MemLp (driftAt D.positive.le D.rows r) 2 (volume.restrict (Ioc (s:ℝ) (r:ℝ))) := by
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
  have hmeas : AEStronglyMeasurable L (volume.restrict (Ioc (s:ℝ) (t:ℝ))) :=
    (Rows.stronglyMeasurable hrow hk).aestronglyMeasurable.congr
      (by filter_upwards [show ∀ᵐ q ∂volume.restrict (Ioc (s:ℝ) (t:ℝ)), q ∈ A from hA] with q hq; exact indicator_of_mem hq _)
  apply MemLp.mono_measure (μ := volume.restrict (Ioc (s:ℝ) (t:ℝ)))
    (Measure.restrict_mono (Ioc_subset_Ioc le_rfl (show (r:ℝ) ≤ t from hr)) le_rfl)
  let C := √(exp (a^2*r/2))
  refine (D.energy.const_smul C).of_le hmeas (Eventually.of_forall fun q => ?_)
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (show 0 ≤ C from sqrt_nonneg _)]
  let d := r-q.toNNReal
  have hd : (d:ℝ) ≤ r := NNReal.coe_le_coe.mpr tsub_le_self
  have hop : ‖heatOp D.positive.le d.property‖ ≤ √(exp (a^2*(d:ℝ)/2)) :=
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  refine ((heatOp D.positive.le d.property).norm_compLp_le _).trans
    (mul_le_mul_of_nonneg_right (hop.trans (Real.sqrt_le_sqrt (exp_le_exp.mpr ?_))) (norm_nonneg _))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (sq_nonneg _)) (by norm_num)

theorem solves_iff {W : WhiteNoise P F} {D : Data P F s t a} {Y : Trial P F s t a} :
    Solves W D Y ↔ ∀ q, ∀ hq : q ∈ Icc s t, Y.state q = step W D Y hq :=
  ⟨fun h q hq => (h q hq).2,
    fun h q hq => ⟨(D.drift_mem hq.2).integrable (by norm_num),h q hq⟩⟩

end SheTheorem.Linear
