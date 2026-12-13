module

public import SheTheorem.SpatialCrossTerms
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal

noncomputable section
namespace SheTheorem

private theorem integral_sum_mul_sum {α ι κ : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype ι] [Fintype κ] (f : ι → α → ℝ) (g : κ → α → ℝ)
    (h : ∀ i j, Integrable (fun z => f i z * g j z) μ) :
    (∫ z, (∑ i, f i z) * (∑ j, g j z) ∂μ) =
      ∑ i, ∑ j, ∫ z, f i z * g j z ∂μ := by
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ fun j _ => h i j)]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => h i j

private theorem memLp_tensor_two {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {f : α → ℝ} {g : β → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun z : α × β => f z.1 * g z.2) 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq
    (hf.aemeasurable.comp_fst.mul hg.aemeasurable.comp_snd).aestronglyMeasurable).2
  have h := ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf).mul_prod
    ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).1 hg)
  simpa only [Pi.mul_apply, mul_pow] using h

/-- Spatial representation on a time slab with left endpoint s. -/
structure ElementarySlab {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (s : ℝ≥0) where
  count : ℕ
  cell : Fin count → SpatialCell
  coeff : Fin count → Ω → ℝ
  measurable : ∀ i, Measurable[F s] (coeff i)
  squareIntegrable : ∀ i, MemLp (coeff i) 2 P

namespace ElementarySlab
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {s : ℝ≥0}

def spatial (a : ElementarySlab P F s) (ω : Ω) (x : ℝ) : ℝ :=
  ∑ i, (a.cell i).carrier.indicator (fun _ => a.coeff i ω) x

theorem spatial_memLp [SFinite P] (a : ElementarySlab P F s) :
    MemLp (fun z : Ω × ℝ => a.spatial z.1 z.2) 2 (P.prod volume) := by
  apply memLp_finsetSum Finset.univ
  intro i _
  have h := memLp_tensor_two (a.squareIntegrable i) (memLp_indicator_const 2
    (a.cell i).measurable.nullMeasurableSet (1 : ℝ) (.inr (a.cell i).finiteVolume))
  refine (memLp_congr_ae ?_).mp h
  filter_upwards [] with z
  by_cases hz : z.2 ∈ (a.cell i).carrier <;> simp [indicator, hz]

variable [IsProbabilityMeasure P]

def integral (a : ElementarySlab P F s) (W : WhiteNoise P F) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i, blockIntegral W (a.cell i) s t (a.coeff i) ω

theorem memLp_integral (a : ElementarySlab P F s) (W : WhiteNoise P F) {t} (hst : s ≤ t) :
    MemLp (a.integral W t) 2 P :=
  memLp_finsetSum Finset.univ fun i _ => (blockIntegral_isometry W (a.cell i) hst (a.measurable i)
    (a.squareIntegrable i)).1

theorem crossMoment (a b : ElementarySlab P F s) (W : WhiteNoise P F) {t} (hst : s ≤ t) :
    (∫ ω, a.integral W t ω * b.integral W t ω ∂P) =
    ∑ i, ∑ j, (∫ ω, a.coeff i ω * b.coeff j ω ∂P) *
      (((t : ℝ) - s) * volume.real ((a.cell i).carrier ∩ (b.cell j).carrier)) := by
  unfold integral
  rw [integral_sum_mul_sum]
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      blockIntegral_crossMoment W _ _ hst (a.measurable i) (b.measurable j)
        (a.squareIntegrable i) (b.squareIntegrable j)
  · exact fun i j => (blockIntegral_isometry W _ hst (a.measurable i) (a.squareIntegrable i)).1.integrable_mul
      (blockIntegral_isometry W _ hst (b.measurable j) (b.squareIntegrable j)).1

theorem orthogonal (a : ElementarySlab P F s) {u : ℝ≥0} (b : ElementarySlab P F u)
    (W : WhiteNoise P F) {t v} (hst : s ≤ t) (htu : t ≤ u) (huv : u ≤ v) :
    (∫ ω, a.integral W t ω * b.integral W v ω ∂P) = 0 := by
  unfold integral
  rw [integral_sum_mul_sum]
  · simp only [blockIntegral_crossMoment_of_le W _ _ hst htu (a.measurable _) (b.measurable _)
      (a.squareIntegrable _) (b.squareIntegrable _), Finset.sum_const_zero]
  · exact fun i j => (blockIntegral_isometry W _ hst (a.measurable i) (a.squareIntegrable i)).1.integrable_mul
      (blockIntegral_isometry W _ huv (b.measurable j) (b.squareIntegrable j)).1

omit [IsProbabilityMeasure P] in
private theorem spatialPair (a b : ElementarySlab P F s) (ω : Ω) :
    (∫ x, a.spatial ω x * b.spatial ω x) =
      ∑ i, ∑ j, a.coeff i ω * b.coeff j ω * volume.real ((a.cell i).carrier ∩ (b.cell j).carrier) := by
  let term (i : Fin a.count) (j : Fin b.count) := fun x : ℝ =>
    (a.cell i).carrier.indicator (fun _ => a.coeff i ω) x *
    (b.cell j).carrier.indicator (fun _ => b.coeff j ω) x
  have he (i j) : term i j = ((a.cell i).carrier ∩ (b.cell j).carrier).indicator
      (fun _ => a.coeff i ω * b.coeff j ω) := by
    funext x
    by_cases hx : x ∈ (a.cell i).carrier <;> by_cases hy : x ∈ (b.cell j).carrier <;>
      simp [term, Set.indicator, hx, hy]
  have hi (i j) : Integrable (term i j) volume := by
    rw [he]
    exact (integrableOn_const (measure_ne_top_of_subset inter_subset_left (a.cell i).finiteVolume)).integrable_indicator
      ((a.cell i).measurable.inter (b.cell j).measurable)
  unfold spatial
  rw [integral_sum_mul_sum _ _ hi]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (∫ x, term i j x) = _
  rw [he, integral_indicator_const _ ((a.cell i).measurable.inter (b.cell j).measurable)]
  exact mul_comm _ _

/-- The duration times the expected spatial inner product of the actual fields. -/
theorem crossEnergy (a b : ElementarySlab P F s) (W : WhiteNoise P F) {t} (hst : s ≤ t) :
    (∫ ω, a.integral W t ω * b.integral W t ω ∂P) =
      ((t : ℝ) - s) * ∫ ω, (∫ x, a.spatial ω x * b.spatial ω x) ∂P := by
  rw [a.crossMoment b W hst]
  simp only [spatialPair]
  have hi (i j) : Integrable (fun ω => a.coeff i ω * b.coeff j ω *
      volume.real ((a.cell i).carrier ∩ (b.cell j).carrier)) P :=
    ((a.squareIntegrable i).integrable_mul (b.squareIntegrable j)).mul_const _
  rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ fun j _ => hi i j)]
  simp_rw [integral_finsetSum Finset.univ (fun j _ => hi _ j), integral_mul_const]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end ElementarySlab

/-- Finite ordered slabs. Gaps and zero-duration slabs are permitted. -/
structure ElementaryGrid (n : ℕ) where
  left : Fin n → ℝ≥0
  right : Fin n → ℝ≥0
  ordered : ∀ i, left i ≤ right i
  separated : ∀ i j, i < j → right i ≤ left j

namespace ElementaryGrid

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {n : ℕ} (G : ElementaryGrid n)

abbrev Data (P : Measure Ω) (F : Filtration ℝ≥0 m) := ∀ i, ElementarySlab P F (G.left i)

def integral (a : G.Data P F) (W : WhiteNoise P F) (ω : Ω) : ℝ :=
  ∑ i, (a i).integral W (G.right i) ω

theorem memLp_integral (a : G.Data P F) (W : WhiteNoise P F) :
    MemLp (G.integral a W) 2 P :=
  memLp_finsetSum Finset.univ fun i _ => (a i).memLp_integral W (G.ordered i)

/-- Off-diagonal time terms vanish, leaving the spatial inner products of the actual slabs. -/
theorem crossEnergy (a b : G.Data P F) (W : WhiteNoise P F) :
    (∫ ω, G.integral a W ω * G.integral b W ω ∂P) =
      ∑ i, (((G.right i : ℝ) - G.left i) *
        ∫ ω, (∫ x, (a i).spatial ω x * (b i).spatial ω x) ∂P) := by
  unfold integral
  rw [integral_sum_mul_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · exact (a i).crossEnergy (b i) W (G.ordered i)
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with h | h
      · simpa only [mul_comm] using (b j).orthogonal (a i) W (G.ordered j)
          (G.separated j i h) (G.ordered i)
      · exact (a i).orthogonal (b j) W (G.ordered i) (G.separated i j h) (G.ordered j)
    · simp
  · exact fun i j => ((a i).memLp_integral W (G.ordered i)).integrable_mul
      ((b j).memLp_integral W (G.ordered j))

theorem isometry (a : G.Data P F) (W : WhiteNoise P F) :
    (∫ ω, G.integral a W ω ^ 2 ∂P) =
      ∑ i, (((G.right i : ℝ) - G.left i) * ∫ ω, (∫ x, (a i).spatial ω x ^ 2) ∂P) := by
  simpa only [sq] using G.crossEnergy a a W

/-- Extend the field by zero outside the slabs; real time uses ordinary Lebesgue measure. -/
def field (a : G.Data P F) (q : ℝ) (ω : Ω) (x : ℝ) : ℝ :=
  ∑ i, (Ioc (G.left i : ℝ) (G.right i : ℝ)).indicator (fun _ => (a i).spatial ω x) q

private theorem unique_time {i j : Fin n} {q : ℝ}
    (hi : q ∈ Ioc (G.left i : ℝ) (G.right i : ℝ))
    (hj : q ∈ Ioc (G.left j : ℝ) (G.right j : ℝ)) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (not_lt_of_ge (hi.2.trans (G.separated i j h)) hj.1)
  · exact h
  · exact False.elim (not_lt_of_ge (hj.2.trans (G.separated j i h)) hi.1)

omit [IsProbabilityMeasure P] in
theorem field_of_mem (a : G.Data P F) {i : Fin n} {q : ℝ}
    (hq : q ∈ Ioc (G.left i : ℝ) (G.right i : ℝ)) (ω : Ω) (x : ℝ) :
    G.field a q ω x = (a i).spatial ω x := by
  unfold field
  rw [Finset.sum_eq_single i, indicator_of_mem hq]
  · intro j _ hji
    exact indicator_of_notMem (fun hj => hji (G.unique_time hj hq)) _
  · simp

omit [IsProbabilityMeasure P] in
/-- The represented field on nonnegative time is predictable in the shared interface. -/
theorem predictable_field (a : G.Data P F) :
    PredictableField F (fun q ω x => G.field a (q : ℝ) ω x) := by
  have he (q : ℝ≥0) (ω : Ω) (x : ℝ) :
      G.field a q ω x = ∑ i, ∑ j, ((a i).cell j).field (G.left i) (G.right i)
        ((a i).coeff j) q ω x := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hq : q ∈ Ioc (G.left i) (G.right i)
    · have hr : (q : ℝ) ∈ Ioc (G.left i : ℝ) (G.right i : ℝ) := hq
      rw [indicator_of_mem hr]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hx : x ∈ ((a i).cell j).carrier <;> simp [SpatialCell.field, indicator, hx, hq.1, hq.2]
    · have hr : (q : ℝ) ∉ Ioc (G.left i : ℝ) (G.right i : ℝ) := hq
      rw [indicator_of_notMem hr]
      simp [SpatialCell.field, show ¬ (G.left i < q ∧ q ≤ G.right i) from hq]
  unfold PredictableField
  simp_rw [he]
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    ((a i).cell j).predictable_field _ _ ((a i).measurable j)

/-- The bilinear identity with real time integrated explicitly. -/
theorem integral_pair_field (a b : G.Data P F) (W : WhiteNoise P F) :
    (∫ ω, G.integral a W ω * G.integral b W ω ∂P) =
      ∫ q : ℝ, ∫ ω, (∫ x, G.field a q ω x * G.field b q ω x) ∂P := by
  let I := fun i => Ioc (G.left i : ℝ) (G.right i : ℝ)
  let E := fun i => ∫ ω, (∫ x, (a i).spatial ω x * (b i).spatial ω x) ∂P
  have he (q : ℝ) : (∫ ω, (∫ x, G.field a q ω x * G.field b q ω x) ∂P) =
      ∑ i, (I i).indicator (fun _ => E i) q := by
    classical
    by_cases h : ∃ i, q ∈ I i
    · obtain ⟨i, hi⟩ := h
      rw [Finset.sum_eq_single i, indicator_of_mem hi]
      · simp only [G.field_of_mem a hi, G.field_of_mem b hi, E]
      · intro j _ hji
        exact indicator_of_notMem (fun hj => hji (G.unique_time hj hi)) _
      · simp
    · have hout (i) : q ∉ I i := fun hi => h ⟨i, hi⟩
      simp [field, I, show ∀ i, q ∉ Ioc (G.left i : ℝ) (G.right i : ℝ) from hout]
  rw [G.crossEnergy a b W]
  simp_rw [he]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => by
      rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le
        (show (G.left i : ℝ) ≤ G.right i from G.ordered i)]
      rfl
  · intro i _
    exact (integrableOn_const (measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc

theorem field_isometry (a : G.Data P F) (W : WhiteNoise P F) :
    (∫ ω, G.integral a W ω ^ 2 ∂P) = ∫ q : ℝ, ∫ ω, (∫ x, G.field a q ω x ^ 2) ∂P := by
  simpa only [sq] using G.integral_pair_field a a W

/-- Equal fields on the same grid give equal integrals, even when their cell
counts, spatial decompositions and coefficient functions differ. -/
theorem integral_congr_field (a b : G.Data P F) (W : WhiteNoise P F)
    (hab : ∀ᵐ q : ℝ, ∀ᵐ ω ∂P, G.field a q ω =ᵐ[volume] G.field b q ω) :
    G.integral a W =ᵐ[P] G.integral b W := by
  have transfer (c : G.Data P F) :
      (∫ ω, G.integral a W ω * G.integral c W ω ∂P) =
        ∫ ω, G.integral b W ω * G.integral c W ω ∂P := by
    rw [G.integral_pair_field, G.integral_pair_field]
    apply integral_congr_ae
    filter_upwards [hab] with q hq
    apply integral_congr_ae
    filter_upwards [hq] with ω hω
    apply integral_congr_ae
    filter_upwards [hω] with x hx
    rw [hx]
  let X := G.integral a W
  let Y := G.integral b W
  have hx : MemLp X 2 P := G.memLp_integral a W
  have hy : MemLp Y 2 P := G.memLp_integral b W
  have hx2 : Integrable (fun ω => X ω * X ω) P := hx.integrable_mul hx
  have hxy : Integrable (fun ω => X ω * Y ω) P := hx.integrable_mul hy
  have hy2 : Integrable (fun ω => Y ω * Y ω) P := hy.integrable_mul hy
  have hdiff : Integrable (fun ω => (X ω - Y ω)^2) P :=
    (memLp_two_iff_integrable_sq (hx.sub hy).aestronglyMeasurable).mp (hx.sub hy)
  have hz : (∫ ω, (X ω - Y ω)^2 ∂P) = 0 := by
    have he : (fun ω => (X ω - Y ω)^2) =
        fun ω => X ω * X ω + Y ω * Y ω - 2 * (X ω * Y ω) := by funext ω; ring
    have hsum : Integrable (fun ω => X ω * X ω + Y ω * Y ω) P := hx2.add hy2
    have hd : Integrable (fun ω => 2 * (X ω * Y ω)) P := hxy.const_mul 2
    rw [he, integral_sub hsum hd, integral_add hx2 hy2, integral_const_mul]
    have h₁ : (∫ ω, X ω * X ω ∂P) = ∫ ω, X ω * Y ω ∂P := by
      simpa only [X, Y, mul_comm] using transfer a
    have h₂ : (∫ ω, X ω * Y ω ∂P) = ∫ ω, Y ω * Y ω ∂P := transfer b
    linarith
  have hz' := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (X ω - Y ω)) hdiff).mp hz
  filter_upwards [hz'] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

/-- Field in time × (sample × space), with the actual product measure. -/
def productField (a : G.Data P F) (z : ℝ × Ω × ℝ) : ℝ := G.field a z.1 z.2.1 z.2.2

theorem field_memLp (a : G.Data P F) :
    MemLp (G.productField a) 2 (volume.prod (P.prod volume)) := by
  unfold productField field
  apply memLp_finsetSum Finset.univ
  intro i _
  let I := Ioc (G.left i : ℝ) (G.right i : ℝ)
  have hI : volume I ≠ ⊤ := measure_Ioc_lt_top.ne
  have h := memLp_tensor_two (memLp_indicator_const 2
    measurableSet_Ioc.nullMeasurableSet (1 : ℝ) (.inr hI)) (a i).spatial_memLp
  refine (memLp_congr_ae ?_).mp h
  filter_upwards [] with z
  by_cases hz : z.1 ∈ I <;> simp [indicator, I] at hz ⊢

theorem product_isometry (a : G.Data P F) (W : WhiteNoise P F) :
    (∫ ω, G.integral a W ω ^ 2 ∂P) =
      ∫ z, G.productField a z ^ 2 ∂volume.prod (P.prod volume) := by
  have h := G.field_memLp a
  have h₂ := (memLp_two_iff_integrable_sq h.aestronglyMeasurable).1 h
  rw [integral_prod _ h₂, G.field_isometry]
  apply integral_congr_ae
  filter_upwards [h₂.prod_right_ae] with q hq
  exact (integral_prod _ hq).symm

theorem integral_congr_productField (a b : G.Data P F) (W : WhiteNoise P F)
    (hab : G.productField a =ᵐ[volume.prod (P.prod volume)] G.productField b) :
    G.integral a W =ᵐ[P] G.integral b W := by
  apply G.integral_congr_field a b W
  exact (Measure.ae_ae_of_ae_prod hab).mono fun _ h => Measure.ae_ae_of_ae_prod h

end ElementaryGrid
end SheTheorem
