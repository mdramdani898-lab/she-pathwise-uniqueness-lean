module
public import SheTheorem.Linear.PositiveFlow

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear.Ito
open WeightedConvolution HilbertIntegral Point

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {a : ℝ} {f : α → ℝ → ℝ}

def avg (f : α → ℝ → ℝ) (δ : ℝ≥0) (p : α × ℝ) := heatAverage (f p.1) δ p.2

theorem avg_meas (hm : Measurable (Function.uncurry f)) (δ : ℝ≥0) :
    Measurable (avg f δ) := Smooth.smooth_measurable hm δ

theorem norm2 {β : Type*} [MeasurableSpace β] {ν : Measure β} {g : β → ℝ} (hg : MemLp g 2 ν) :
    ‖hg.toLp _‖ ^ 2 = ∫ z, g z^2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with z hz
  simp [hz,sq]

omit [SFinite μ] in
theorem avg_rows (ha : 0 < a) (hm : Measurable (Function.uncurry f))
    (hi : MemLp (Function.uncurry f) 2 (μ.prod (spatialMeasure a))) :
    ∃ X : State μ a, Rows f X ∧ ∀ δ : ℝ≥0, Rows (fun z => heatAverage (f z) (δ:ℝ))
      ((flow ha δ).compLpL 2 μ X) := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial ha
  obtain ⟨X,hx⟩ := exists_rows hm (μ := μ) (δ := spatialMeasure a) (by
    erw [← lintegral_prod _ (hm.pow_const 2).ennreal_ofReal.aemeasurable]
    exact (lintegral_ofReal_ne_top_iff_integrable (hm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _)).mpr (sq_int hi))
  refine ⟨X,hx,fun δ => rows_of_agrees (Smooth.smooth_measurable hm δ) ?_⟩
  filter_upwards [hx.agrees,(flow ha δ).coeFn_compLpL X] with z hz he
  rw [he]
  exact heatOp_row ha.le δ.property _ hz

omit [SFinite μ] in
theorem avg_mem (ha : 0 < a) (hm : Measurable (Function.uncurry f))
    (hi : MemLp (Function.uncurry f) 2 (μ.prod (spatialMeasure a))) (δ : ℝ≥0) :
    MemLp (avg f δ) 2 (μ.prod (spatialMeasure a)) :=
  ((avg_rows ha hm hi).choose_spec.2 δ).square

theorem avg_limit (ha : 0 < a) (hm : Measurable (Function.uncurry f))
    (hi : MemLp (Function.uncurry f) 2 (μ.prod (spatialMeasure a))) :
    Tendsto (fun δ => (avg_mem ha hm hi δ).toLp _) (𝓝 0) (𝓝 (hi.toLp _)) := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial ha
  obtain ⟨X,hx,hh⟩ := avg_rows ha hm hi
  have h : Tendsto (fun δ : ℝ≥0 => ∫ p, ‖flow ha δ (X p) - X p‖ ^ 2 ∂μ)
      (𝓝 0) (𝓝 0) := by
    rw [← integral_zero α ℝ (μ := μ)]
    apply tendsto_integral_filter_of_dominated_convergence (fun p => 9 * ‖X p‖^2)
    · filter_upwards [] with δ
      exact ((((flow ha δ).continuous.comp_stronglyMeasurable
        (Lp.stronglyMeasurable X)).sub (Lp.stronglyMeasurable X)).norm.pow 2).aestronglyMeasurable
    · filter_upwards [flow_bound ha] with δ hd
      filter_upwards [] with p
      have he : ‖flow ha δ (X p) - X p‖ ≤ 3 * ‖X p‖ :=
        (norm_sub_le _ _).trans (by linarith [((flow ha δ).le_opNorm (X p)).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))])
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq (by ring)
    · exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp X).aestronglyMeasurable).mp
        (Lp.memLp X)).const_mul 9
    · filter_upwards [] with p
      simpa using (((flow_limit ha (X p)).sub_const (X p)).norm.pow 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs := h.sqrt
  rw [Real.sqrt_zero] at hs
  apply hs.congr
  intro δ
  let V := (flow ha δ).compLpL 2 μ X
  have he : ‖V - X‖^2 = ∫ p, ‖flow ha δ (X p) - X p‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub V X,(flow ha δ).coeFn_compLpL X] with p hp hu
    change V p = flow ha δ (X p) at hu
    rw [hp,Pi.sub_apply,hu,real_inner_self_eq_norm_sq]
  have he' : ‖V-X‖^2 = ∫ z, ((avg f δ - Function.uncurry f) z)^2 ∂μ.prod (spatialMeasure a) := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,integral_prod _
      (sq_int ((avg_mem ha hm hi δ).sub hi))]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub V X,hx.agrees,(hh δ).agrees] with z hz h₁ h₂
    rw [hz,Pi.sub_apply,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (V z) (X z),h₁,h₂] with x h₃ h₄ h₅
    change V z x = _ at h₅
    simp only [Real.inner_apply,h₃,Pi.sub_apply,h₄,h₅,sq]; rfl
  rw [← he,he',← norm2 ((avg_mem ha hm hi δ).sub hi),MemLp.toLp_sub,Real.sqrt_sq (norm_nonneg _)]

end SheTheorem.Linear.Ito
