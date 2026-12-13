module
public import SheTheorem.Linear.SmoothCovariance

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear.Smooth
open WeightedConvolution

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H G : SolutionField Ω} (W : WhiteNoise P F)
    (ε T : ℝ≥0) (D E : SpatialCell)

theorem both_pred (h : PredictableField F H) (g : PredictableField F G) :
    PredictableField F (H+G) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact h.add g

omit [IsProbabilityMeasure P] in
theorem both_mem (hf : MemLp (zeroExtendField H) 2 (noiseMeasure P))
    (gf : MemLp (zeroExtendField G) 2 (noiseMeasure P)) :
    MemLp (zeroExtendField (H+G)) 2 (noiseMeasure P) := by
  refine (hf.add gf).ae_eq (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply,zeroExtendField]
  split <;> simp

theorem both_integral (h : PredictableField F H) (g : PredictableField F G)
    (hf : MemLp (zeroExtendField H) 2 (noiseMeasure P))
    (gf : MemLp (zeroExtendField G) 2 (noiseMeasure P)) (t : ℝ≥0) :
    integralUpTo W (both_pred h g) (both_mem hf gf) t =
      integralUpTo W h hf t + integralUpTo W g gf t := by
  unfold integralUpTo predictableIntegral
  rw [← map_add]
  apply congrArg (closureIntegral W)
  apply Subtype.ext
  apply Lp.ext
  let h₁ := timeWindow_memLp hf 0 t
  let h₂ := timeWindow_memLp gf 0 t
  let h₃ := timeWindow_memLp (both_mem hf gf) 0 t
  refine h₃.coeFn_toLp.trans (EventuallyEq.trans ?_ (Lp.coeFn_add (h₁.toLp _) (h₂.toLp _)).symm)
  filter_upwards [h₁.coeFn_toLp,h₂.coeFn_toLp] with z hz₁ hz₂
  simp only [Pi.add_apply,hz₁,hz₂,zeroExtendField,timeWindow]
  split_ifs <;> simp

omit m in
theorem deterministic_energy {f : ℝ → ℝ} (hf : MemLp f 2 volume)
    {t : ℝ≥0} {ω : Ω} (h : ∀ q ∈ Ioc 0 t, H q ω = f) :
    realEnergy H t ω = (t:ℝ) * ∫ y, f y ^ 2 := by
  have hi := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have he : pathEnergy H t ω =
      ∫⁻ _ in Ioc (0:ℝ) t, ∫⁻ y, ‖f y ^ 2‖ₑ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    rw [spatialEnergy,h q.toNNReal (Point.clock_mem (s := 0) (t := t) (by simpa using hq))]
  erw [realEnergy,he,lintegral_const,Measure.restrict_apply_univ,ENNReal.toReal_mul,
    ← Measure.real_def,Real.volume_real_Ioc_of_le t.property,sub_zero,mul_comm]
  congr 1
  simpa [Real.norm_of_nonneg (sq_nonneg _)] using (integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable).symm

theorem polarization (f g : ℝ → ℝ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ y, (f y + g y)^2) =
      (∫ y, f y^2) + (∫ y, g y^2) + 2 * (∫ y, f y*g y) := by
  have h₁ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have h₂ := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have h₃ : Integrable (fun y => f y * g y) := hf.integrable_mul hg
  rw [← integral_const_mul,← integral_add h₁ h₂]
  erw [← integral_add (h₁.add h₂) (h₃.const_mul 2)]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [Pi.add_apply]
  ring

def coeff (Ω : Type*) (ε T : ℝ≥0) (D : SpatialCell) :=
  field ε (block 0 T (univ : Set Ω) D)

omit m in
theorem coeff_eq {q : ℝ≥0} (hq : q ∈ Ioc 0 T) (ω : Ω) :
    coeff Ω ε T D q ω = profile ε D := by
  have he : block 0 T univ D q ω = cell D := by
    funext z
    simp [block,SpatialCell.field,hq,cell]
  rw [coeff,field,he,profile]

theorem coeff_pred : PredictableField F (coeff Ω ε T D) :=
  pred ε (block_pred T (F := F) (s := 0) MeasurableSet.univ D)

theorem coeff_mem : MemLp (zeroExtendField (coeff Ω ε T D)) 2 (noiseMeasure P) := by
  let F₀ : Filtration ℝ≥0 m := ⊥
  exact mem ε (block_pred T (F := F₀) (s := 0) MeasurableSet.univ D)
    (block_mem bot_le (F := F₀) MeasurableSet.univ D)

end SheTheorem.Linear.Smooth
