module
public import SheTheorem.BochnerSections

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.HilbertIntegral
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {δ : Measure ℝ}

private theorem time_sq [IsFiniteMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫ q, f q ∂μ)^2 ≤ ‖Lp.const 2 μ (1:ℝ)‖^2 * ∫ q, f q^2 ∂μ := by
  let u := Lp.const 2 μ (1:ℝ)
  let v := hf.toLp _
  have h : (∫ q, f q ∂μ) = ⟪u,v⟫_ℝ := by
    rw [← pair_column _ _ hf.coeFn_toLp]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 μ (1:ℝ)] with q hq
    unfold u; rw [hq]; simp
  have hv : ‖v‖^2 = ∫ q, f q^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with q hq
    unfold v; rw [hq]; simp [sq]
  rw [h,← hv,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

theorem integral_memLp [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : α × β → ℝ}
    (hf : MemLp f 2 (μ.prod ν)) : MemLp (fun z => ∫ q, f (q,z) ∂μ) 2 ν := by
  have hs := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hm : AEStronglyMeasurable (fun z => ∫ q, f (q,z) ∂μ) ν :=
    hf.aestronglyMeasurable.prod_swap.integral_prod_right'
  rw [memLp_two_iff_integrable_sq hm]
  refine (hs.integral_prod_right.const_mul (‖Lp.const 2 μ (1:ℝ)‖^2)).mono' (hm.pow 2) ?_
  filter_upwards [hs.prod_left_ae,hf.aestronglyMeasurable.prodMk_right] with z hz hzm
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact time_sq ((memLp_two_iff_integrable_sq hzm).mpr hz)

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure δ]
  {f g : β → ℝ → ℝ} {X Y : Lp (Lp ℝ 2 δ) 2 ν}

theorem Rows.norm (hx : Rows f X) :
    ‖X‖^2 = ∫ z, (f z.1 z.2)^2 ∂ν.prod δ := by
  erw [← real_inner_self_eq_norm_sq,L2.inner_def,
    integral_prod _ ((memLp_two_iff_integrable_sq hx.square.aestronglyMeasurable).mp hx.square)]
  apply integral_congr_ae
  filter_upwards [hx.agrees] with w hw
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hw] with x hx'
  simp [hx',sq]

theorem Rows.dist (hx : Rows f X) (hy : Rows g Y) :
    dist X Y ^ 2 = ∫ z, (f z.1 z.2 - g z.1 z.2)^2 ∂ν.prod δ := by
  rw [dist_eq_norm]
  apply Rows.norm (f := fun w x => f w x - g w x)
  refine ⟨hx.square.sub hy.square,?_⟩
  filter_upwards [hx.agrees,hy.agrees,Lp.coeFn_sub X Y] with w hw hwy he
  rw [he,Pi.sub_apply]
  exact (Lp.coeFn_sub (X w) (Y w)).trans (hw.sub hwy)

omit [IsFiniteMeasure ν] [IsFiniteMeasure δ] in
private theorem product_test (u : Lp ℝ 2 ν) (v : Lp ℝ 2 δ) :
    MemLp (fun z : β × ℝ => u z.1 * v z.2) 2 (ν.prod δ) := by
  apply (memLp_two_iff_integrable_sq (show AEStronglyMeasurable
    (fun z : β × ℝ => u z.1 * v z.2) (ν.prod δ) from
    (Lp.aestronglyMeasurable u).comp_fst.mul (Lp.aestronglyMeasurable v).comp_snd)).mpr
  simpa only [mul_pow] using
    ((memLp_two_iff_integrable_sq (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)).mul_prod
    ((memLp_two_iff_integrable_sq (Lp.memLp v).aestronglyMeasurable).mp (Lp.memLp v))

private theorem Rows.pure (hx : Rows f X) (u : Lp ℝ 2 ν) (v : Lp ℝ 2 δ) :
    ⟪pureField u v,X⟫_ℝ = ∫ z, u z.1 * v z.2 * f z.1 z.2 ∂ν.prod δ := by
  have hi := product_test u v
  erw [hx.pairing, integral_prod_symm _ (hi.integrable_mul hx.square)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with w
  simp only [Pi.mul_apply,Function.uncurry]; ring

variable {A : α → Lp (Lp ℝ 2 δ) 2 ν} {k : α → β → ℝ → ℝ}

theorem Rows.stronglyMeasurable (h : ∀ q, Rows (k q) (A q))
    (hm : Measurable (fun z : α × β × ℝ => k z.1 z.2.1 z.2.2)) :
    StronglyMeasurable A :=
  stronglyMeasurable_sections (f := fun q (z : β × ℝ) => k q z.1 z.2) hm (fun q => (h q).square)
    A (fun q r => (h q).dist (h r))

/-- Ordinary Fubini with values in the nested Hilbert space. -/
theorem Rows.integral (h : ∀ q, Rows (k q) (A q))
    (hm : Measurable (fun z : α × β × ℝ => k z.1 z.2.1 z.2.2))
    (ha : MemLp A 2 μ) :
    (∀ᵐ z ∂ν.prod δ, Integrable (fun q => k q z.1 z.2) μ) ∧
    Rows (fun w x => ∫ q, k q w x ∂μ) (∫ q, A q ∂μ) := by
  let K := fun z : α × β × ℝ => k z.1 z.2.1 z.2.2
  have hK : MemLp K 2 (μ.prod (ν.prod δ)) := by
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable,
      integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun q =>
      (memLp_two_iff_integrable_sq (h q).square.aestronglyMeasurable).mp (h q).square,?_⟩
    apply ((memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha).congr
    filter_upwards [] with q
    rw [(h q).norm]
    simp [Real.norm_eq_abs]
  refine ⟨(hK.integrable (by norm_num)).prod_left_ae,?_⟩
  have hg := integral_memLp hK
  have hmg : Measurable (fun z : β × ℝ => ∫ q, k q z.1 z.2 ∂μ) :=
    (hm.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  have hi := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  obtain ⟨Y,hY⟩ := exists_rows (μ := ν) (δ := δ) (f := fun w x => ∫ q, k q w x ∂μ)
    hmg (by
      rw [← lintegral_prod _ (hmg.pow_const 2).ennreal_ofReal.aemeasurable]
      exact (lintegral_ofReal_ne_top_iff_integrable (hmg.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun _ => sq_nonneg _)).mpr hi)
  suffices (∫ q, A q ∂μ) = Y by rwa [this]
  let : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  apply ext_pure
  intro u v
  let p (z : β × ℝ) := u z.1 * v z.2
  have hp : MemLp p 2 (ν.prod δ) := product_test u v
  have hp' : MemLp (fun z : α × β × ℝ => p z.2) 2 (μ.prod (ν.prod δ)) := by
    rw [memLp_two_iff_integrable_sq hp.aestronglyMeasurable.comp_snd]
    exact ((memLp_two_iff_integrable_sq hp.aestronglyMeasurable).mp hp).comp_snd μ
  change innerSL ℝ (pureField u v) (∫ q, A q ∂μ) = _
  rw [← ContinuousLinearMap.integral_comp_comm _ (ha.integrable (by norm_num)),hY.pure]
  trans ∫ z, p z.2 * K z ∂μ.prod (ν.prod δ)
  · erw [integral_prod _ (hp'.integrable_mul hK)]
    apply integral_congr_ae
    exact Eventually.of_forall fun q => (h q).pure u v
  · erw [integral_prod_symm _ (hp'.integrable_mul hK)]
    apply integral_congr_ae
    filter_upwards [] with z
    exact integral_const_mul (p z) (fun q => K (q,z))

end SheTheorem.HilbertIntegral
