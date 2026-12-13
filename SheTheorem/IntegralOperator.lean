module

public import SheTheorem.CommonRefinement
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace SheTheorem
namespace ElementarySlab

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {s : ℝ≥0}

/-- Concatenating the spatial cells allows independent decompositions on the same time slab. -/
def append (a b : ElementarySlab P F s) : ElementarySlab P F s where
  count := a.count + b.count
  cell := Fin.append a.cell b.cell
  coeff := Fin.append a.coeff b.coeff
  measurable i := by induction i using Fin.addCases <;> simp [a.measurable, b.measurable]
  squareIntegrable i := by induction i using Fin.addCases <;> simp [a.squareIntegrable, b.squareIntegrable]

def scale (r : ℝ) (a : ElementarySlab P F s) : ElementarySlab P F s where
  count := a.count
  cell := a.cell
  coeff i ω := r * a.coeff i ω
  measurable i := measurable_const.mul (a.measurable i)
  squareIntegrable i := (a.squareIntegrable i).const_smul r

theorem spatial_append (a b : ElementarySlab P F s) (ω x) :
    (a.append b).spatial ω x = a.spatial ω x + b.spatial ω x := by
  change (∑ i : Fin (a.count + b.count), (Fin.append a.cell b.cell i).carrier.indicator
    (fun _ => Fin.append a.coeff b.coeff i ω) x) = _
  rw [Fin.sum_univ_add (a := a.count) (b := b.count)]
  simp [spatial]

theorem spatial_scale (r : ℝ) (a : ElementarySlab P F s) (ω x) :
    (a.scale r).spatial ω x = r * a.spatial ω x := by
  simp only [spatial, scale, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x ∈ (a.cell i).carrier <;> simp [indicator, h]

variable [IsProbabilityMeasure P]

theorem integral_append (a b : ElementarySlab P F s) (W : WhiteNoise P F) (t ω) :
    (a.append b).integral W t ω = a.integral W t ω + b.integral W t ω := by
  change (∑ i : Fin (a.count + b.count), blockIntegral W (Fin.append a.cell b.cell i) s t
    (Fin.append a.coeff b.coeff i) ω) = _
  rw [Fin.sum_univ_add (a := a.count) (b := b.count)]
  simp [integral]

theorem integral_scale (r : ℝ) (a : ElementarySlab P F s) (W : WhiteNoise P F) (t ω) :
    (a.scale r).integral W t ω = r * a.integral W t ω := by
  simp [integral, scale, blockIntegral, Finset.mul_sum, mul_assoc]
  rfl

end ElementarySlab

namespace ElementaryGrid
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {n : ℕ} (G : ElementaryGrid n)

/-- The class represented by the actual field in the ambient product L². -/
def fieldClass (a : G.Data P F) := (G.field_memLp a).toLp (G.productField a)

/-- The class of the stochastic integral of the representation. -/
def integralClass (a : G.Data P F) (W : WhiteNoise P F) :=
  (G.memLp_integral a W).toLp (G.integral a W)

theorem fieldClass_append (a b : G.Data P F) :
    G.fieldClass (fun i => (a i).append (b i)) = G.fieldClass a + G.fieldClass b := by
  unfold fieldClass
  rw [← MemLp.toLp_add]
  apply MemLp.toLp_congr
  filter_upwards [] with z
  simp only [Pi.add_apply, productField, field, ElementarySlab.spatial_append, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : z.1 ∈ Ioc (G.left i : ℝ) (G.right i : ℝ) <;> simp [indicator, h]

theorem integralClass_append (a b : G.Data P F) (W : WhiteNoise P F) :
    G.integralClass (fun i => (a i).append (b i)) W = G.integralClass a W + G.integralClass b W := by
  unfold integralClass
  rw [← MemLp.toLp_add]
  apply MemLp.toLp_congr
  filter_upwards [] with ω
  simp [integral, ElementarySlab.integral_append, Finset.sum_add_distrib]

theorem fieldClass_scale (r : ℝ) (a : G.Data P F) :
    G.fieldClass (fun i => (a i).scale r) = r • G.fieldClass a := by
  unfold fieldClass
  rw [← MemLp.toLp_const_smul]
  apply MemLp.toLp_congr
  filter_upwards [] with z
  simp only [Pi.smul_apply, smul_eq_mul, productField, field, ElementarySlab.spatial_scale, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : z.1 ∈ Ioc (G.left i : ℝ) (G.right i : ℝ) <;> simp [indicator, h]

theorem integralClass_scale (r : ℝ) (a : G.Data P F) (W : WhiteNoise P F) :
    G.integralClass (fun i => (a i).scale r) W = r • G.integralClass a W := by
  unfold integralClass
  rw [← MemLp.toLp_const_smul]
  apply MemLp.toLp_congr
  filter_upwards [] with ω
  simp [integral, ElementarySlab.integral_scale, Finset.mul_sum]

theorem fieldClass_transfer {S : Finset ℝ≥0} (hS : G.endpoints ⊆ S) (a : G.Data P F) :
    (boundaryGrid S).fieldClass (G.transfer hS a) = G.fieldClass a :=
  MemLp.toLp_congr _ _ (Eventually.of_forall fun _ => G.field_transfer hS a _ _ _)

theorem integralClass_transfer {S : Finset ℝ≥0} (hS : G.endpoints ⊆ S) (a : G.Data P F)
    (W : WhiteNoise P F) :
    (boundaryGrid S).integralClass (G.transfer hS a) W = G.integralClass a W :=
  MemLp.toLp_congr _ _ (G.integral_transfer hS a W).symm

end ElementaryGrid

variable {Ω : Type*} {m : MeasurableSpace Ω}
abbrev FieldL2 (P : Measure Ω) := Lp ℝ 2 ((volume : Measure ℝ).prod (P.prod (volume : Measure ℝ)))

/-- A finite grid and the stochastic data on its slabs. -/
structure GridRep (P : Measure Ω) (F : Filtration ℝ≥0 m) where
  count : ℕ
  grid : ElementaryGrid count
  data : grid.Data P F

namespace GridRep
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}

def field (r : GridRep P F) : FieldL2 P := r.grid.fieldClass r.data
def value (r : GridRep P F) (W : WhiteNoise P F) : Lp ℝ 2 P := r.grid.integralClass r.data W

theorem value_congr {a b : GridRep P F} (W : WhiteNoise P F) (h : a.field = b.field) :
    a.value W = b.value W :=
  a.grid.toLp_integral_congr_grids b.grid a.data b.data W
    ((MemLp.toLp_eq_toLp_iff (a.grid.field_memLp a.data) (b.grid.field_memLp b.data)).1 h)

def plus (a b : GridRep P F) : GridRep P F :=
  let S := a.grid.endpoints ∪ b.grid.endpoints
  ⟨S.card, ElementaryGrid.boundaryGrid S, fun j =>
    (a.grid.transfer (S := S) Finset.subset_union_left a.data j).append
      (b.grid.transfer (S := S) Finset.subset_union_right b.data j)⟩

theorem field_plus (a b : GridRep P F) : (a.plus b).field = a.field + b.field := by
  unfold plus field
  rw [ElementaryGrid.fieldClass_append, ElementaryGrid.fieldClass_transfer,
    ElementaryGrid.fieldClass_transfer]

theorem value_plus (a b : GridRep P F) (W : WhiteNoise P F) :
    (a.plus b).value W = a.value W + b.value W := by
  unfold plus value
  rw [ElementaryGrid.integralClass_append, ElementaryGrid.integralClass_transfer,
    ElementaryGrid.integralClass_transfer]

def scale (c : ℝ) (a : GridRep P F) : GridRep P F :=
  ⟨a.count, a.grid, fun i => (a.data i).scale c⟩

theorem field_scale (c : ℝ) (a : GridRep P F) : (a.scale c).field = c • a.field :=
  a.grid.fieldClass_scale c a.data

theorem value_scale (c : ℝ) (a : GridRep P F) (W : WhiteNoise P F) :
    (a.scale c).value W = c • a.value W := a.grid.integralClass_scale c a.data W

private theorem norm_sq_toLp {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {f : α → ℝ} (h : MemLp f 2 μ) : ‖h.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  simp [hx, sq]

theorem norm_value (a : GridRep P F) (W : WhiteNoise P F) : ‖a.value W‖ = ‖a.field‖ := by
  have h : ‖a.value W‖ ^ 2 = ‖a.field‖ ^ 2 :=
    (norm_sq_toLp (a.grid.memLp_integral a.data W)).trans
      ((a.grid.product_isometry a.data W).trans (norm_sq_toLp (a.grid.field_memLp a.data)).symm)
  nlinarith [norm_nonneg (a.value W), norm_nonneg a.field]

end GridRep

/-- The represented elementary fields inside ambient product L², independent of the noise. -/
def elementarySubspace (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) :
    Submodule ℝ (FieldL2 P) where
  carrier := Set.range (GridRep.field (P := P) (F := F))
  zero_mem' := by
    let G : ElementaryGrid 0 := ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    let a : GridRep P F := ⟨0, G, fun i => i.elim0⟩
    exact ⟨a.scale 0, by simp [GridRep.field_scale]⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a.plus b, a.field_plus b⟩
  smul_mem' := by
    rintro c _ ⟨a, rfl⟩
    exact ⟨a.scale c, a.field_scale c⟩

variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}

/-- Choose grid data for an element of the represented subspace. -/
def representative (x : elementarySubspace P F) : GridRep P F :=
  Classical.choose (show ∃ a : GridRep P F, a.field = x.val from x.property)

theorem representative_spec (x : elementarySubspace P F) : (representative x).field = x.val :=
  Classical.choose_spec (show ∃ a : GridRep P F, a.field = x.val from x.property)

/-- The stochastic integral as a real linear isometry on the elementary subspace. -/
def elementaryIntegral (W : WhiteNoise P F) : elementarySubspace P F →ₗᵢ[ℝ] Lp ℝ 2 P where
  toFun x := (representative x).value W
  map_add' x y := by
    rw [← GridRep.value_plus]
    apply GridRep.value_congr W
    rw [GridRep.field_plus, representative_spec, representative_spec, representative_spec]
    rfl
  map_smul' c x := by
    change (representative (c • x)).value W = c • (representative x).value W
    rw [← GridRep.value_scale]
    apply GridRep.value_congr W
    rw [GridRep.field_scale, representative_spec, representative_spec]
    rfl
  norm_map' x := by
    change ‖(representative x).value W‖ = ‖x.val‖
    rw [GridRep.norm_value, representative_spec]

def GridRep.element (a : GridRep P F) : elementarySubspace P F := ⟨a.field, a, rfl⟩

@[simp] theorem elementaryIntegral_grid (W : WhiteNoise P F) (a : GridRep P F) :
    elementaryIntegral W a.element = a.value W :=
  GridRep.value_congr W (representative_spec a.element)

/-- The canonical inclusion into the subspace closure has dense range. -/
theorem denseElementary :
    DenseRange (Submodule.inclusion (elementarySubspace P F).le_topologicalClosure) :=
  (denseRange_inclusion_iff subset_closure).2 subset_rfl

/-- Mean-square extension to the closure of elementary predictable fields. -/
def closureIntegral (W : WhiteNoise P F) :
    (elementarySubspace P F).topologicalClosure →ₗᵢ[ℝ] Lp ℝ 2 P :=
  (elementaryIntegral W).toLinearMap.extendOfIsometry
    (e := Submodule.inclusion (elementarySubspace P F).le_topologicalClosure) denseElementary
    (fun x => (elementaryIntegral W).norm_map x)

@[simp] theorem closureIntegral_elementary (W : WhiteNoise P F) (x : elementarySubspace P F) :
    closureIntegral W (Submodule.inclusion (elementarySubspace P F).le_topologicalClosure x) =
      elementaryIntegral W x :=
  LinearMap.extendOfIsometry_eq _ _ _ _

@[simp] theorem closureIntegral_grid (W : WhiteNoise P F) (a : GridRep P F) :
    closureIntegral W (Submodule.inclusion (elementarySubspace P F).le_topologicalClosure a.element) =
      a.value W := (closureIntegral_elementary W a.element).trans (elementaryIntegral_grid W a)

end SheTheorem
