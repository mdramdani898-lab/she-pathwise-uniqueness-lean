module
public import SheTheorem.Linear.Noise

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear.Smooth
open WeightedConvolution HilbertIntegral

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a : ℝ} {X Y : State P a} {C D : ℝ → Lp ℝ 2 P} {f : Ω → ℝ → ℝ}

/-- Identify the Hilbert output by its scalar spatial sections. Null sets in
the sample variable may depend on the spatial coordinate. -/
def Columns (X : State P a) (C : ℝ → Lp ℝ 2 P) : Prop :=
  ∃ f : Ω → ℝ → ℝ, Rows f X ∧
    ∀ᵐ x ∂spatialMeasure a, (fun ω => f ω x) =ᵐ[P] (C x : Ω → ℝ)

omit [IsProbabilityMeasure P] in
theorem column_sq {x : ℝ} (h : (fun ω => f ω x) =ᵐ[P] (C x : Ω → ℝ)) :
    (∫ ω, f ω x ^ 2 ∂P) = ‖C x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with ω hw
  simp [hw,sq]

theorem Columns.energy (hx : Columns X C) (ha : 0 < a) :
    Integrable (fun x => ‖C x‖^2) (spatialMeasure a) ∧
    ‖X‖^2 = ∫ x, ‖C x‖^2 ∂spatialMeasure a := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial ha
  obtain ⟨f,hf,h⟩ := hx
  have hi := (memLp_two_iff_integrable_sq hf.square.aestronglyMeasurable).mp hf.square
  have he : (fun x => ∫ ω, f ω x ^ 2 ∂P) =ᵐ[spatialMeasure a] (fun x => ‖C x‖^2) :=
    h.mono fun x hx => column_sq (C := C) hx
  refine ⟨hi.integral_prod_right.congr he,?_⟩
  erw [hf.norm,integral_prod_symm _ hi]
  exact integral_congr_ae he

omit [IsProbabilityMeasure P] in
theorem Columns.sub (hx : Columns X C) (hy : Columns Y D) :
    Columns (X-Y) (C-D) := by
  obtain ⟨f,hf,h⟩ := hx
  obtain ⟨g,hg,k⟩ := hy
  refine ⟨f-g,⟨hf.square.sub hg.square,?_⟩,?_⟩
  · filter_upwards [hf.agrees,hg.agrees,Lp.coeFn_sub X Y] with ω h₁ h₂ he
    rw [he,Pi.sub_apply]
    filter_upwards [h₁,h₂,Lp.coeFn_sub (X ω) (Y ω)] with x hx hy hz
    simp only [Pi.sub_apply,hx,hy,hz]
  filter_upwards [h,k] with x hx hy
  filter_upwards [hx,hy,Lp.coeFn_sub (C x) (D x)] with ω h₁ h₂ he
  simp only [Pi.sub_apply,he,h₁,h₂]

theorem Columns.le (hx : Columns X C) (hy : Columns Y D) (ha : 0 < a)
    (hle : ∀ᵐ x ∂spatialMeasure a, ‖C x‖ ≤ ‖D x‖) : ‖X‖ ≤ ‖Y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [(hx.energy ha).2,(hy.energy ha).2]
  exact integral_mono_ae (hx.energy ha).1 (hy.energy ha).1
    (hle.mono fun _ h => pow_le_pow_left₀ (norm_nonneg _) h 2)

theorem Columns.lift (hx : Columns X C) (ha : 0 < a) (hm : Measurable (Function.uncurry f))
    (h : ∀ᵐ x ∂spatialMeasure a, (fun ω => f ω x) =ᵐ[P] (D x : Ω → ℝ))
    (hle : ∀ᵐ x ∂spatialMeasure a, ‖D x‖ ≤ ‖C x‖) :
    ∃ Y : State P a, Rows f Y := by
  have hi : Integrable (fun z => Function.uncurry f z ^ 2) (P.prod (spatialMeasure a)) := by
    rw [integrable_prod_iff' (hm.pow_const 2).aestronglyMeasurable]
    constructor
    · filter_upwards [h] with x hh
      have hd := (Lp.memLp (D x)).ae_eq hh.symm
      exact (memLp_two_iff_integrable_sq hd.aestronglyMeasurable).mp hd
    · simp only [Real.norm_of_nonneg (sq_nonneg _)]
      refine (hx.energy ha).1.mono' (hm.pow_const 2).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
      filter_upwards [h,hle] with x hh he
      change ‖∫ ω, f ω x ^ 2 ∂P‖ ≤ _
      rw [column_sq (C := D) hh,Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) he 2
  apply exists_rows hm
  erw [← lintegral_prod (μ := P) (ν := spatialMeasure a) _ (hm.pow_const 2).ennreal_ofReal.aemeasurable]
  exact (lintegral_ofReal_ne_top_iff_integrable (hm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _)).mpr hi

theorem Columns.limit (hx : Columns X C) (ha : 0 < a)
    {U : ℝ≥0 → State P a} {V : ℝ≥0 → ℝ → Lp ℝ 2 P} (h : ∀ ε, Columns (U ε) (V ε))
    (hle : ∀ ε, ∀ᵐ x ∂spatialMeasure a, ‖V ε x‖ ≤ ‖C x‖)
    (ht : ∀ᵐ x ∂spatialMeasure a, Tendsto (fun ε => V ε x) (𝓝 0) (𝓝 (C x))) :
    Tendsto U (𝓝 0) (𝓝 X) := by
  have e (ε) := ((h ε).sub hx).energy ha
  have hl : Tendsto (fun ε => ∫ x, ‖V ε x - C x‖^2 ∂spatialMeasure a) (𝓝 0) (𝓝 0) := by
    convert tendsto_integral_filter_of_dominated_convergence (μ := spatialMeasure a)
      (f := fun _ => (0 : ℝ)) (l := 𝓝 (0 : ℝ≥0))
      (F := fun ε x => ‖V ε x - C x‖ ^ 2) (fun x => 4 * ‖C x‖ ^ 2)
      (Eventually.of_forall fun ε => (e ε).1.aestronglyMeasurable) ?_
      ((hx.energy ha).1.const_mul 4) ?_ using 1 <;> try simp
    · filter_upwards [] with ε
      filter_upwards [hle ε] with x hε
      have he : ‖V ε x - C x‖ ≤ 2 * ‖C x‖ := (norm_sub_le _ _).trans (by linarith)
      exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq (by ring)
    · filter_upwards [ht] with x he
      simpa using ((he.sub_const (C x)).norm.pow 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs := hl.sqrt
  rw [Real.sqrt_zero] at hs
  apply hs.congr
  intro ε
  exact (congrArg Real.sqrt (e ε).2.symm).trans (Real.sqrt_sq (norm_nonneg _))

end SheTheorem.Linear.Smooth
