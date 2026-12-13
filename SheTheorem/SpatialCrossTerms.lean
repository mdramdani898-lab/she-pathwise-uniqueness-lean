module

public import SheTheorem.ElementaryIntegral
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

namespace SheTheorem

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Polarization of the second moment for two square-integrable variables. -/
private theorem integral_mul_of_memLp_two {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω => f ω * g ω) P ∧
    (∫ ω, f ω * g ω ∂P) = (1 / 2 : ℝ) *
      ((∫ ω, (f ω + g ω) ^ 2 ∂P) - (∫ ω, f ω ^ 2 ∂P) - (∫ ω, g ω ^ 2 ∂P)) := by
  have hfg : MemLp (fun ω => f ω + g ω) 2 P := hf.add hg
  have hsqf := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf
  have hsqg := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).1 hg
  have hsqfg := (memLp_two_iff_integrable_sq hfg.aestronglyMeasurable).1 hfg
  have heq : (fun ω => f ω * g ω) =
      (fun ω => (1 / 2 : ℝ) * ((f ω + g ω) ^ 2 - f ω ^ 2 - g ω ^ 2)) := by
    funext ω
    ring
  have hdiff : Integrable (fun ω => (f ω + g ω)^2 - f ω^2) P := hsqfg.sub hsqf
  rw [heq]
  exact ⟨((hsqfg.sub hsqf).sub hsqg).const_mul _, by
    rw [integral_const_mul, integral_sub hdiff hsqg, integral_sub hsqfg hsqf]⟩

variable [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}

/-- Gaussian white noise has Lebesgue covariance on intersections. -/
theorem WhiteNoise.integral_mul_value (W : WhiteNoise P F) (A B : NoiseSet) :
    (∫ ω, W.value A ω * W.value B ω ∂P) = volume.real (A.carrier ∩ B.carrier) := by
  obtain ⟨hA, hmA⟩ := W.secondMoment A
  obtain ⟨hB, hmB⟩ := W.secondMoment B
  have hsum : (∫ ω, (W.value A ω + W.value B ω) ^ 2 ∂P) =
      volume.real A.carrier + volume.real (A.carrier ∩ B.carrier) +
        (volume.real (A.carrier ∩ B.carrier) + volume.real B.carrier) := by
    simpa [Fin.sum_univ_two, Set.inter_comm B.carrier A.carrier] using
      (W.sum_secondMoment (![A, B] : Fin 2 → NoiseSet) (fun _ => 1)).2
  rw [(integral_mul_of_memLp_two hA hB).2, hsum, hmA, hmB]
  ring

/-- Cross moment on a common time slab, allowing overlapping spatial cells. -/
theorem blockIntegral_crossMoment (W : WhiteNoise P F) (D E : SpatialCell)
    {s t : ℝ≥0} (hst : s ≤ t) {η θ : Ω → ℝ}
    (hη : Measurable[F s] η) (hθ : Measurable[F s] θ)
    (hη₂ : MemLp η 2 P) (hθ₂ : MemLp θ 2 P) :
    (∫ ω, blockIntegral W D s t η ω * blockIntegral W E s t θ ω ∂P) =
      (∫ ω, η ω * θ ω ∂P) *
        (((t : ℝ) - s) * volume.real (D.carrier ∩ E.carrier)) := by
  let A := D.rectangle s t
  let B := E.rectangle s t
  have hfuture (C : NoiseSet) (hC : ∀ p ∈ C.carrier, (s : ℝ) < p.1) :
      Measurable[futureNoise W.value s] (W.value C) := by
    apply measurable_iff_comap_le.mpr
    exact le_iSup (fun Q : {Q : NoiseSet // ∀ p ∈ Q.carrier, (s : ℝ) < p.1} =>
      MeasurableSpace.comap (W.value Q.val) inferInstance) ⟨C, hC⟩
  have hAB : Measurable[futureNoise W.value s] (fun ω => W.value A ω * W.value B ω) :=
    (hfuture A fun _ hp => hp.1.1).mul (hfuture B fun _ hp => hp.1.1)
  have hi : IndepFun (fun ω => η ω * θ ω) (fun ω => W.value A ω * W.value B ω) P :=
    indep_of_indep_of_le (W.future s) (hη.mul hθ).comap_le hAB.comap_le
  have hηθ := (integral_mul_of_memLp_two hη₂ hθ₂).1
  have hWA_WB := (integral_mul_of_memLp_two (W.secondMoment A).1 (W.secondMoment B).1).1
  have harea : volume.real (A.carrier ∩ B.carrier) =
      ((t : ℝ) - s) * volume.real (D.carrier ∩ E.carrier) := by
    change volume.real ((_ ×ˢ _) ∩ (_ ×ˢ _)) = _
    rw [prod_inter_prod, inter_self, Measure.volume_eq_prod, measureReal_prod_prod,
      Real.volume_real_Ioc_of_le (a := (s : ℝ)) (b := (t : ℝ)) hst]
  calc
    _ = ∫ ω, (η ω * θ ω) * (W.value A ω * W.value B ω) ∂P := by
      apply integral_congr_ae
      filter_upwards [] with ω
      simp only [blockIntegral, A, B]
      ring
    _ = (∫ ω, η ω * θ ω ∂P) * ∫ ω, W.value A ω * W.value B ω ∂P :=
      hi.integral_fun_mul_eq_mul_integral hηθ.aestronglyMeasurable hWA_WB.aestronglyMeasurable
    _ = _ := by rw [W.integral_mul_value A B, harea]

/-- A later noise increment is centered and independent of the earlier block
and the later left-endpoint coefficient together. Touching slabs are allowed. -/
theorem blockIntegral_crossMoment_of_le (W : WhiteNoise P F) (D E : SpatialCell)
    {s t u v : ℝ≥0} (hst : s ≤ t) (htu : t ≤ u)
    {η θ : Ω → ℝ} (hη : Measurable[F s] η) (hθ : Measurable[F u] θ)
    (hη₂ : MemLp η 2 P) (hθ₂ : MemLp θ 2 P) :
    (∫ ω, blockIntegral W D s t η ω * blockIntegral W E u v θ ω ∂P) = 0 := by
  let X := blockIntegral W D s t η
  let B := E.rectangle u v
  have hX : Measurable[F u] X :=
    (hη.mono (F.mono (hst.trans htu)) le_rfl).mul
      (W.past u (D.rectangle s t) fun _ hp => hp.1.2.trans htu)
  have hi := W.indep_of_past (hX.mul hθ) B (fun _ hp => hp.1.1)
  have hprod := (integral_mul_of_memLp_two (blockIntegral_isometry W D hst hη hη₂).1 hθ₂).1
  calc
    _ = ∫ ω, (X ω * θ ω) * W.value B ω ∂P := by
      apply integral_congr_ae
      filter_upwards [] with ω
      exact (mul_assoc _ _ _).symm
    _ = _ := (hi.integral_fun_mul_eq_mul_integral hprod.aestronglyMeasurable
      (W.measurable B).aestronglyMeasurable).trans (by rw [W.centered B, mul_zero])

end SheTheorem
