module

public import SheTheorem.HilbertDuality
public import SheTheorem.SpatialL2

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.HilbertIntegral

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {δ : Measure ℝ}
    [SFinite μ] [SFinite ν] [SFinite δ]

/-- Section compatibility of a product field and a Bochner L² class. -/
structure Rows (f : α → ℝ → ℝ) (X : Lp (Lp ℝ 2 δ) 2 μ) : Prop where
  square : MemLp (Function.uncurry f) 2 (μ.prod δ)
  agrees : ∀ᵐ z ∂μ, (X z : ℝ → ℝ) =ᵐ[δ] f z

omit [SFinite μ] in
theorem exists_rows {f : α → ℝ → ℝ} (hm : Measurable (Function.uncurry f))
    (hi : (∫⁻ z, ∫⁻ x, ENNReal.ofReal (f z x ^ 2) ∂δ ∂μ) ≠ ∞) :
    ∃ X : Lp (Lp ℝ 2 δ) 2 μ, Rows f X := by
  obtain ⟨Y,hY,hy,_⟩ := WeightedConvolution.spatialL2 hm hi
  refine ⟨hY.toLp _,?_,?_⟩
  · rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable,
      ← lintegral_ofReal_ne_top_iff_integrable (hm.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun _ => sq_nonneg _),
      lintegral_prod _ (hm.pow_const 2).ennreal_ofReal.aemeasurable]
    exact hi
  · filter_upwards [hY.coeFn_toLp,hy] with z hz ha
    rwa [hz]

variable {f : α → ℝ → ℝ} {g : β → ℝ → ℝ}
    {X : Lp (Lp ℝ 2 δ) 2 μ} {Y : Lp (Lp ℝ 2 δ) 2 ν}

theorem Rows.pairing (hx : Rows f X) (u : Lp ℝ 2 μ) (v : Lp ℝ 2 δ) :
    ⟪pureField u v,X⟫_ℝ = ∫ x, v x * (∫ z, u z * f z x ∂μ) ∂δ := by
  let p (z : α × ℝ) := u z.1 * v z.2
  have hp : MemLp p 2 (μ.prod δ) := by
    have hm : Measurable p := ((Lp.stronglyMeasurable u).measurable.comp measurable_fst).mul
      ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
    have hi := ((memLp_two_iff_integrable_sq (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)).mul_prod
      ((memLp_two_iff_integrable_sq (Lp.memLp v).aestronglyMeasurable).mp (Lp.memLp v))
    simpa only [p,mul_pow] using hi
  let k (z : α × ℝ) := p z * f z.1 z.2
  have hi : Integrable k (μ.prod δ) := hp.integrable_mul hx.square
  calc
    _ = ∫ z, k z ∂μ.prod δ := by
      rw [L2.inner_def,integral_prod _ hi]
      apply integral_congr_ae
      filter_upwards [pureField_ae u v,hx.agrees] with z hz hxz
      rw [hz,real_inner_smul_left,L2.inner_def,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hxz] with x hx'
      simp only [k,p,Real.inner_apply,hx']
      ring
    _ = _ := by
      rw [integral_prod_symm _ hi]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with z
      simp only [k,p]
      ring

omit [SFinite μ] in
theorem pair_column {h : α → ℝ} (u v : Lp ℝ 2 μ) (hv : (v : α → ℝ) =ᵐ[μ] h) :
    (∫ z, u z * h z ∂μ) = ⟪u,v⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv] with z hz
  rw [Real.inner_apply,hz,mul_comm]

variable (D : Submodule ℝ (Lp ℝ 2 μ)) [CompleteSpace D] (I : D →ₗᵢ[ℝ] Lp ℝ 2 ν)

/-- The weak and strong forms of the kernel domain coincide. This transports
predictability from the scalar sections without selecting common null sets. -/
theorem Rows.mem (hx : Rows f X)
    (hf : ∀ᵐ x ∂δ, ∃ k : D, (k.val : α → ℝ) =ᵐ[μ] (fun z => f z x)) :
    X ∈ domain D (Lp ℝ 2 δ) := by
  let : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  apply mem_of_projections D (completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace D)).isClosed
  intro v
  rw [← D.orthogonal_orthogonal]
  apply (Dᗮ.mem_orthogonal _).mpr
  intro u hu
  change ⟪u,(innerSL ℝ v).compLp X⟫_ℝ = 0
  rw [← inner_pure_left,hx.pairing]
  apply integral_eq_zero_of_ae
  filter_upwards [hf] with x hxx
  obtain ⟨k,hk⟩ := hxx
  rw [pair_column u k.val hk,(D.mem_orthogonal' u).mp hu k.val k.property,mul_zero]
  rfl

/-- Stochastic Fubini by duality. No measurability of a chosen family of
scalar L² representatives is assumed. -/
theorem of_sections (hx : Rows f X) (hy : Rows g Y)
    (hf : ∀ᵐ x ∂δ, ∃ k : D, (k.val : α → ℝ) =ᵐ[μ] (fun z => f z x) ∧
      (I k : β → ℝ) =ᵐ[ν] (fun z => g z x)) :
    ∃ hk : X ∈ domain D (Lp ℝ 2 δ), integral D I _ ⟨X,hk⟩ = Y := by
  let : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  refine ⟨hx.mem D (hf.mono fun x hxx => by
    obtain ⟨k,hk,_⟩ := hxx; exact ⟨k,hk⟩),?_⟩
  apply ext_pure
  intro z v
  rw [adjoint_test]
  change ⟪pureField (I.toContinuousLinearMap.adjoint z).val v,X⟫_ℝ = _
  rw [hx.pairing,hy.pairing]
  apply integral_congr_ae
  filter_upwards [hf] with x hxx
  obtain ⟨k,hk,hy'⟩ := hxx
  rw [pair_column _ k.val hk,pair_column _ (I k) hy']
  exact congrArg (fun c : ℝ => v x * c) (I.toContinuousLinearMap.adjoint_inner_left k z)

end SheTheorem.HilbertIntegral
