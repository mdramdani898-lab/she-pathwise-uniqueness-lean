module

public import SheTheorem.HilbertIntegral
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal InnerProductSpace
noncomputable section
namespace SheTheorem.HilbertIntegral

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (D : Submodule ℝ (Lp ℝ 2 μ)) (I : D →ₗᵢ[ℝ] Lp ℝ 2 ν)

omit [CompleteSpace H] in
theorem ext_pure {X Y : Lp H 2 μ}
    (he : ∀ (f : Lp ℝ 2 μ) (v : H), ⟪pureField f v,X⟫_ℝ = ⟪pureField f v,Y⟫_ℝ) : X = Y := by
  let d := TopologicalSpace.denseSeq H
  have hc (v : H) : (innerSL ℝ v).compLp X = (innerSL ℝ v).compLp Y :=
    ext_inner_left ℝ fun f => by rw [← inner_pure_left,← inner_pure_left,he]
  have hd (i : ℕ) : ∀ᵐ z ∂μ, ⟪d i,X z⟫_ℝ = ⟪d i,Y z⟫_ℝ := by
    filter_upwards [(innerSL ℝ (d i)).coeFn_compLp X,
      (innerSL ℝ (d i)).coeFn_compLp Y] with z hx hy
    rw [hc] at hx
    exact hx.symm.trans hy
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hd] with z hz
  apply ext_inner_left ℝ
  intro v
  exact (TopologicalSpace.denseRange_denseSeq H).induction_on v
    (isClosed_eq (continuous_id'.inner continuous_const) (continuous_id'.inner continuous_const)) hz

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem proj_pure (v w : H) (f : Lp ℝ 2 μ) :
    (innerSL ℝ v).compLpL 2 μ (pureField f w) = ⟪v,w⟫_ℝ • f := by
  apply Lp.ext
  filter_upwards [(innerSL ℝ v).coeFn_compLp (pureField f w),pureField_ae f w,
    Lp.coeFn_smul ⟪v,w⟫_ℝ f] with z h1 h2 h3
  change (innerSL ℝ v).compLp (pureField f w) z = _
  rw [h1,h2,h3,innerSL_apply_apply,real_inner_smul_right,Pi.smul_apply,smul_eq_mul,mul_comm]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem project_mem (hc : IsClosed (D : Set (Lp ℝ 2 μ))) {K : Lp H 2 μ}
    (hk : K ∈ domain D H) (v : H) : (innerSL ℝ v).compLpL 2 μ K ∈ D := by
  let A := (innerSL ℝ v).compLpL 2 μ
  have hs : simple D H ≤ D.comap A.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,w,rfl⟩
    change (innerSL ℝ v).compLpL 2 μ (pureField f.val w) ∈ D
    rw [proj_pure]
    exact D.smul_mem _ f.property
  exact (simple D H).topologicalClosure_minimal hs (hc.preimage A.continuous) hk

/-- Completeness of deterministic-vector finite sums. A kernel is in the
domain precisely when every scalar coordinate belongs to the scalar domain. -/
theorem mem_of_projections (hc : IsClosed (D : Set (Lp ℝ 2 μ))) {K : Lp H 2 μ}
    (hk : ∀ v : H, (innerSL ℝ v).compLpL 2 μ K ∈ D) : K ∈ domain D H := by
  let S := domain D H
  have hS : IsClosed (S : Set (Lp H 2 μ)) := (simple D H).isClosed_topologicalClosure
  let : CompleteSpace S := hS.isComplete.completeSpace_coe
  let R := K - S.starProjection K
  have hp : S.starProjection K ∈ domain D H := (S.orthogonalProjectionOnto K).property
  have ho : R ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal K
  have hz (v : H) : (innerSL ℝ v).compLp R = 0 := by
    let f := (innerSL ℝ v).compLpL 2 μ R
    have hf : f ∈ D := by
      unfold f R
      rw [map_sub]
      exact D.sub_mem (hk v) (project_mem D hc hp v)
    have hh := (S.mem_orthogonal R).mp ho _ (pure_mem D ⟨f,hf⟩ v)
    rw [inner_pure_left] at hh
    exact inner_self_eq_zero.mp hh
  have hr : R = 0 := by
    apply ext_pure
    intro f v
    rw [inner_pure_left,hz,inner_zero_right,inner_zero_right]
  exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp hr).symm

variable [CompleteSpace D]

omit [TopologicalSpace.SeparableSpace H] in
theorem adjoint_test (K : domain D H) (z : Lp ℝ 2 ν) (v : H) :
    ⟪pureField z v,integral D I H K⟫_ℝ =
      ⟪pureField (I.toContinuousLinearMap.adjoint z).val v,K.val⟫_ℝ := by
  let u := I.toContinuousLinearMap.adjoint z
  refine (dense_input D I H).induction_on (p := fun k =>
    ⟪pureField z v,integral D I H k⟫_ℝ = ⟪pureField u.val v,k.val⟫_ℝ) K ?_ ?_
  · exact isClosed_eq (continuous_const.inner (integral D I H).continuous)
      (continuous_const.inner continuous_subtype_val)
  intro p
  rw [integral_input]
  change ⟪pureField z v,p.val.2⟫_ℝ = ⟪pureField u.val v,p.val.1⟫_ℝ
  refine Submodule.span_induction (p := fun x _ => ⟪pureField z v,x.2⟫_ℝ =
    ⟪pureField u.val v,x.1⟫_ℝ) ?_ ?_ ?_ ?_ p.property
  · rintro _ ⟨f,w,rfl⟩
    simp only [inner_pure]
    exact congrArg (fun c : ℝ => c * ⟪v,w⟫_ℝ)
      (I.toContinuousLinearMap.adjoint_inner_left f z).symm
  · simp
  · intro x y _ _ hx hy
    simp only [Prod.snd_add,Prod.fst_add,inner_add_right,hx,hy]
  · intro c x _ hx
    simp only [Prod.smul_fst,Prod.smul_snd,real_inner_smul_right,hx]

end SheTheorem.HilbertIntegral
