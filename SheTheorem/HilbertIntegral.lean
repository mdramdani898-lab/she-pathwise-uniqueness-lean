module

public import SheTheorem.PredictableIntegral
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal InnerProductSpace
noncomputable section
namespace SheTheorem.HilbertIntegral

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A deterministic vector times a scalar L² class. -/
def pureField (f : Lp ℝ 2 μ) (v : H) : Lp H 2 μ :=
  (ContinuousLinearMap.toSpanSingleton ℝ v).compLp f

theorem pureField_ae (f : Lp ℝ 2 μ) (v : H) :
    ∀ᵐ z ∂μ, pureField f v z = f z • v :=
  (ContinuousLinearMap.toSpanSingleton ℝ v).coeFn_compLp f

theorem inner_pure_left (f : Lp ℝ 2 μ) (v : H) (g : Lp H 2 μ) :
    ⟪pureField f v,g⟫_ℝ = ⟪f,(innerSL ℝ v).compLp g⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [pureField_ae f v,(innerSL ℝ v).coeFn_compLp g] with z hz ht
  rw [hz,ht,real_inner_smul_left,innerSL_apply_apply,Real.inner_apply,mul_comm]

theorem inner_pure (f g : Lp ℝ 2 μ) (v w : H) :
    ⟪pureField f v,pureField g w⟫_ℝ = ⟪f,g⟫_ℝ * ⟪v,w⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [pureField_ae f v,pureField_ae g w] with z hz ht
  rw [hz,ht,real_inner_smul_left,real_inner_smul_right,Real.inner_apply]
  ring

theorem map_pure (A : H →L[ℝ] E) (f : Lp ℝ 2 μ) (v : H) :
    A.compLpL 2 μ (pureField f v) = pureField f (A v) := by
  apply Lp.ext
  filter_upwards [A.coeFn_compLpL (pureField f v),pureField_ae f v,
    pureField_ae f (A v)] with z hz he hu
  rw [hz,he,hu,map_smul]

variable (D : Submodule ℝ (Lp ℝ 2 μ)) (I : D →ₗᵢ[ℝ] Lp ℝ 2 ν)

/-- The input space is independent of the choice of noise. -/
def simple (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Submodule ℝ (Lp H 2 μ) :=
  Submodule.span ℝ {k | ∃ (f : D) (v : H), k = pureField f.val v}

def domain (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :=
  (simple D H).topologicalClosure

theorem pure_mem (f : D) (v : H) : pureField f.val v ∈ domain D H :=
  (simple D H).le_topologicalClosure (Submodule.subset_span ⟨f,v,rfl⟩)

/-- The finite-sum graph avoids choosing representations of tensors. -/
def graph (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Submodule ℝ (Lp H 2 μ × Lp H 2 ν) :=
  Submodule.span ℝ {p | ∃ (f : D) (v : H), p = (pureField f.val v,pureField (I f) v)}

theorem graph_inner (x y : graph D I H) :
    ⟪x.val.2,y.val.2⟫_ℝ = ⟪x.val.1,y.val.1⟫_ℝ := by
  refine Submodule.span_induction₂
    (p := fun x y _ _ => ⟪x.2,y.2⟫_ℝ = ⟪x.1,y.1⟫_ℝ) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    x.property y.property
  · rintro _ _ ⟨f,v,rfl⟩ ⟨g,w,rfl⟩
    exact (inner_pure _ _ _ _).trans (by
      rw [I.inner_map_map,inner_pure]; rfl)
  · intros; simp
  · intros; simp
  · intro x y z _ _ _ hx hy
    simp only [Prod.fst_add,Prod.snd_add,inner_add_left,hx,hy]
  · intro x y z _ _ _ hy hz
    simp only [Prod.fst_add,Prod.snd_add,inner_add_right,hy,hz]
  · intro c x y _ _ h
    simp only [Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,h]
  · intro c x y _ _ h
    simp only [Prod.smul_fst,Prod.smul_snd,real_inner_smul_right,h]

theorem graph_norm (x : graph D I H) : ‖x.val.2‖ = ‖x.val.1‖ := by
  have h := graph_inner D I x x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem fst_graph (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    (graph D I H).map (LinearMap.fst ℝ _ _) = simple D H := by
  unfold graph simple
  rw [Submodule.map_span]
  congr 1
  ext k
  constructor
  · rintro ⟨_,⟨f,v,rfl⟩,rfl⟩
    exact ⟨f,v,rfl⟩
  · rintro ⟨f,v,rfl⟩
    exact ⟨_,⟨f,v,rfl⟩,rfl⟩

def input (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    graph D I H →ₗ[ℝ] domain D H where
  toFun x := ⟨x.val.1,(simple D H).le_topologicalClosure (by
    rw [← fst_graph D I H]
    exact ⟨x.val,x.property,rfl⟩)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def output (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    graph D I H →ₗ[ℝ] Lp H 2 ν :=
  (LinearMap.snd ℝ _ _).comp (graph D I H).subtype

theorem dense_input (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    DenseRange (input D I H) := by
  have hd : DenseRange (Submodule.inclusion (simple D H).le_topologicalClosure) :=
    (denseRange_inclusion_iff subset_closure).2 subset_rfl
  apply hd.mono
  rintro _ ⟨z,rfl⟩
  have hz : z.val ∈ (graph D I H).map (LinearMap.fst ℝ _ _) := by
    rw [fst_graph]; exact z.property
  obtain ⟨p,hp,he⟩ := hz
  exact ⟨⟨p,hp⟩,Subtype.ext he⟩

variable [CompleteSpace H] [CompleteSpace E]

/-- Mean-square extension of the scalar isometry to Hilbert-valued kernels. -/
def integral (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    domain D H →ₗᵢ[ℝ] Lp H 2 ν :=
  (output D I H).extendOfIsometry (dense_input D I H) (graph_norm D I)

theorem integral_input (p : graph D I H) : integral D I H (input D I H p) = p.val.2 :=
  LinearMap.extendOfIsometry_eq _ _ _ _

theorem integral_pure (f : D) (v : H) :
    integral D I H ⟨pureField f.val v,pure_mem D f v⟩ = pureField (I f) v :=
  integral_input D I ⟨_,Submodule.subset_span ⟨f,v,rfl⟩⟩

omit [CompleteSpace H] [CompleteSpace E] in
theorem map_mem (A : H →L[ℝ] E) {K : Lp H 2 μ} (hk : K ∈ domain D H) :
    A.compLpL 2 μ K ∈ domain D E := by
  let S := (domain D E).comap (A.compLpL 2 μ).toLinearMap
  have hs : simple D H ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,v,rfl⟩
    change A.compLpL 2 μ (pureField f.val v) ∈ domain D E
    rw [map_pure]
    exact pure_mem D _ _
  have hc : IsClosed (S : Set (Lp H 2 μ)) :=
    (simple D E).isClosed_topologicalClosure.preimage (A.compLpL 2 μ).continuous
  exact (simple D H).topologicalClosure_minimal hs hc hk

def transform (A : H →L[ℝ] E) : domain D H →L[ℝ] domain D E :=
  ((A.compLpL 2 μ).comp (domain D H).subtypeL).codRestrict (domain D E)
    (fun k => map_mem D A k.property)

omit [CompleteSpace H] [CompleteSpace E] in
theorem graph_map (A : H →L[ℝ] E) (p : graph D I H) :
    (A.compLpL 2 μ p.val.1,A.compLpL 2 ν p.val.2) ∈ graph D I E := by
  refine Submodule.span_induction
    (p := fun x _ => (A.compLpL 2 μ x.1,A.compLpL 2 ν x.2) ∈ graph D I E)
    ?_ ?_ ?_ ?_ p.property
  · rintro _ ⟨f,v,rfl⟩
    simp only [map_pure]
    exact Submodule.subset_span ⟨f,A v,rfl⟩
  · simp
    exact (graph D I E).zero_mem
  · intro x y _ _ hx hy
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    exact (graph D I E).add_mem hx hy
  · intro c x _ hx
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul]
    exact (graph D I E).smul_mem c hx

/-- Bounded deterministic operators commute with the Hilbert integral.
Both sides are actual equivalence classes in the output L² space. -/
theorem commutes (A : H →L[ℝ] E) (K : domain D H) :
    A.compLpL 2 ν (integral D I H K) = integral D I E (transform D A K) := by
  refine (dense_input D I H).induction_on (p := fun k => A.compLpL 2 ν (integral D I H k) =
    integral D I E (transform D A k)) K ?_ ?_
  · exact isClosed_eq ((A.compLpL 2 ν).continuous.comp (integral D I H).continuous)
      ((integral D I E).continuous.comp (transform D A).continuous)
  · intro p
    rw [integral_input]
    exact (integral_input D I ⟨_,graph_map D I A p⟩).symm

end SheTheorem.HilbertIntegral
