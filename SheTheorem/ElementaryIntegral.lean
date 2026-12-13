module

public import SheTheorem.WhiteNoise
public import Mathlib.Probability.Independence.Integration

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable section

namespace SheTheorem

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- An elementary deterministic spatial test is the indicator of a finite-measure Borel set. -/
structure SpatialCell where
  carrier : Set ℝ
  measurable : MeasurableSet carrier
  finiteVolume : volume carrier ≠ ∞

def SpatialCell.rectangle (D : SpatialCell) (s t : ℝ≥0) : NoiseSet where
  carrier := Ioc (s : ℝ) (t : ℝ) ×ˢ D.carrier
  measurable := measurableSet_Ioc.prod D.measurable
  nonnegTime := fun _ h => s.property.trans h.1.1.le
  finiteVolume := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top D.finiteVolume

/-- The simple integrand is η on the time-space rectangle and zero outside. -/
def SpatialCell.field (D : SpatialCell) (s t : ℝ≥0) (η : Ω → ℝ) (q : ℝ≥0) (ω : Ω) (x : ℝ) : ℝ :=
  (if q ∈ Ioc s t then η ω else 0) * D.carrier.indicator (fun _ => (1 : ℝ)) x

theorem SpatialCell.predictable_field (D : SpatialCell) (s t : ℝ≥0)
    {F : Filtration ℝ≥0 m} {η : Ω → ℝ} (hη : Measurable[F s] η) :
    PredictableField F (D.field s t η) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hg : Measurable (fun p : ℝ≥0 × Ω => if p.1 ∈ Ioc s t then η p.2 else 0) := by
    intro B hB
    by_cases hz : 0 ∈ B
    · convert (measurableSet_predictable_Ioc_prod s t (hη hB.compl)).compl using 1
      ext p
      by_cases hp : s < p.1 ∧ p.1 ≤ t <;> simp [mem_Ioc, hp, hz]
    · convert measurableSet_predictable_Ioc_prod s t (hη hB) using 1
      ext p
      by_cases hp : s < p.1 ∧ p.1 ≤ t <;> simp [mem_Ioc, hp, hz]
  exact (hg.comp measurable_fst).mul
    ((measurable_const.indicator D.measurable).comp measurable_snd)

variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}

/-- Integral of a single elementary block against the specified noise. -/
def blockIntegral (W : WhiteNoise P F) (D : SpatialCell) (s t : ℝ≥0) (η : Ω → ℝ) (ω : Ω) : ℝ :=
  η ω * W.value (D.rectangle s t) ω

theorem blockIntegral_centered (W : WhiteNoise P F) (D : SpatialCell) (s t : ℝ≥0)
    {η : Ω → ℝ} (hη : Measurable[F s] η) (hη₂ : MemLp η 2 P) :
    (∫ ω, blockIntegral W D s t η ω ∂P) = 0 := by
  let A := D.rectangle s t
  have hi := W.indep_of_past hη A (fun _ hp => hp.1.1)
  exact (hi.integral_fun_mul_eq_mul_integral hη₂.aestronglyMeasurable
    (W.measurable A).aestronglyMeasurable).trans (by rw [W.centered A, mul_zero])

omit [IsProbabilityMeasure P] in
/-- Multiplication by an independent square-integrable initial coefficient.
This also proves integrability of the squared product, so no undefined
Bochner integral is used in the factorization. -/
private theorem independent_sq {η X : Ω → ℝ} (hi : IndepFun η X P)
    (hη : MemLp η 2 P) (hX : MemLp X 2 P) :
    MemLp (fun ω => η ω * X ω) 2 P ∧
    (∫ ω, (η ω * X ω) ^ 2 ∂P) = (∫ ω, η ω ^ 2 ∂P) * ∫ ω, X ω ^ 2 ∂P := by
  have hs : IndepFun (fun ω => η ω ^ 2) (fun ω => X ω ^ 2) P :=
    hi.comp (φ := fun x : ℝ => x ^ 2) (ψ := fun x : ℝ => x ^ 2) (by fun_prop) (by fun_prop)
  have hiη := (memLp_two_iff_integrable_sq hη.aestronglyMeasurable).mp hη
  have hiX := (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mp hX
  constructor
  · apply (memLp_two_iff_integrable_sq (hη.aestronglyMeasurable.mul hX.aestronglyMeasurable)).2
    simpa only [mul_pow, Pi.mul_def] using hs.integrable_mul hiη hiX
  · simpa only [mul_pow] using
      hs.integral_fun_mul_eq_mul_integral hiη.aestronglyMeasurable hiX.aestronglyMeasurable

/-- Independence comes from the entire future sigma-field. Gaussian intensity supplies
the second moment; the result includes square integrability of the product. -/
theorem blockIntegral_isometry (W : WhiteNoise P F) (D : SpatialCell) {s t : ℝ≥0} (hst : s ≤ t)
    {η : Ω → ℝ} (hη : Measurable[F s] η) (hη₂ : MemLp η 2 P) :
    MemLp (blockIntegral W D s t η) 2 P ∧
    (∫ ω, blockIntegral W D s t η ω ^ 2 ∂P) =
      (∫ ω, η ω ^ 2 ∂P) * (((t : ℝ) - s) * volume.real D.carrier) := by
  let A := D.rectangle s t
  obtain ⟨hW, hmoment⟩ := W.secondMoment A
  have hi := W.indep_of_past hη A (fun _ h => h.1.1)
  obtain ⟨hm, he⟩ := independent_sq hi hη₂ hW
  have harea : volume.real A.carrier = ((t : ℝ) - s) * volume.real D.carrier := by
    change volume.real (Ioc (s : ℝ) (t : ℝ) ×ˢ D.carrier) = _
    rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ioc_of_le (a := (s : ℝ)) (b := (t : ℝ)) hst]
  exact ⟨hm, he.trans (by rw [hmoment, harea])⟩

/-- A common left-endpoint coefficient times a deterministic spatial simple test.
The cells may overlap. The double sum retains their exact Lebesgue Gram matrix. -/
theorem simpleBlock_isometry (W : WhiteNoise P F) {n : ℕ} (D : Fin n → SpatialCell)
    (c : Fin n → ℝ) {s t : ℝ≥0} (hst : s ≤ t) {η : Ω → ℝ}
    (hη : Measurable[F s] η) (hη₂ : MemLp η 2 P) :
    let X := fun ω => ∑ i, c i * W.value ((D i).rectangle s t) ω
    MemLp (fun ω => η ω * X ω) 2 P ∧
      (∫ ω, (η ω * X ω) ^ 2 ∂P) = (∫ ω, η ω ^ 2 ∂P) *
        (∑ i, ∑ j, c i * c j * (((t : ℝ) - s) * volume.real ((D i).carrier ∩ (D j).carrier))) := by
  let A := fun i => (D i).rectangle s t
  have hm (i : Fin n) : Measurable[futureNoise W.value s] (W.value (A i)) := by
    apply measurable_iff_comap_le.mpr
    exact le_iSup (fun B : {B : NoiseSet // ∀ p ∈ B.carrier, (s : ℝ) < p.1} =>
      MeasurableSpace.comap (W.value B.val) inferInstance) ⟨A i, fun _ hp => hp.1.1⟩
  have hX : Measurable[futureNoise W.value s] (fun ω => ∑ i, c i * W.value (A i) ω) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (hm i)
  obtain ⟨hx, hgram⟩ := W.sum_secondMoment A c
  have hi : IndepFun η (fun ω => ∑ i, c i * W.value (A i) ω) P :=
    indep_of_indep_of_le (W.future s) hη.comap_le hX.comap_le
  obtain ⟨hmul, heq⟩ := independent_sq hi hη₂ hx
  refine ⟨hmul, heq.trans ?_⟩
  rw [hgram]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change _ * volume.real ((_ ×ˢ _) ∩ (_ ×ˢ _)) = _
  rw [prod_inter_prod, inter_self, Measure.volume_eq_prod, measureReal_prod_prod,
    Real.volume_real_Ioc_of_le (a := (s : ℝ)) (b := (t : ℝ)) hst]

end SheTheorem
