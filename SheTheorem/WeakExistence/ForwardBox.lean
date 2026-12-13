module
public import SheTheorem.WeakExistence.ForwardKernel

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw.Forward
open Picard WeightedConvolution HilbertIntegral
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {Y : Ω → FieldPath}
    {b σ : Coefficient} {f : CTem} {T r : ℝ≥0} {M : ℝ} {G B : SolutionField Ω}

abbrev Pt (Ω : Type*) := ℝ × Ω × ℝ
def coeff (B : SolutionField Ω) (z : Pt Ω) := B z.1.toNNReal z.2.1 z.2.2

theorem coeff_meas (hp : PredictableField F B) : Measurable (coeff B) :=
  (measurable_field hp).comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)

def box (T : ℝ≥0) (B : SolutionField Ω) (z : Pt Ω) :=
  coeff B z * weightBox T z.1 z.2.2

private def orderEquiv : Plane × Ω ≃ᵐ Pt Ω :=
  MeasurableEquiv.prodAssoc.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.prodComm)

theorem box_mem (hp : PredictableField F B) (h : SecondBound P B T M 1) :
    MemLp (box T B) 2 (noiseMeasure P) := by
  have hm : Measurable (box T B) := (coeff_meas hp).mul
    (Measurable.ite (measurable_fst measurableSet_Ioc)
      (measurable_const.mul (continuous_abs.measurable.comp measurable_snd.snd)).exp measurable_const)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have mp : MeasurePreserving orderEquiv (volume.prod P) (noiseMeasure P) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact ((MeasurePreserving.id (volume : Measure ℝ)).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc volume volume P)
  apply (mp.integrable_comp_emb orderEquiv.measurableEmbedding).mp
  let A (z : Plane × Ω) := (B z.1.1.toNNReal z.2 z.1.2 * weightBox T z.1.1 z.1.2)^2
  let L := (Ioc (0:ℝ) T).indicator (fun _ => M^2)
  have hi : Integrable (fun z : Plane => L z.1 * exp (-2*|z.2|)) volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator
      measurableSet_Ioc).mul_prod (integrable_exp_neg_abs (by norm_num : (0:ℝ)<2))
  have mr : Measurable A := (hm.pow_const 2).comp mp.measurable
  have aux (z : Plane) : Integrable (fun ω => A (z,ω)) P ∧
      (∫ ω, A (z,ω) ∂P) ≤ L z.1 * exp (-2*|z.2|) := by
    by_cases hz : z.1 ∈ Ioc (0:ℝ) T
    · have hh := h _ (Real.toNNReal_le_iff_le_coe.mpr hz.2) z.2
      simp only [A,L,weightBox,hz,ite_true,indicator_of_mem,mul_pow]
      refine ⟨hh.1.mul_const _,?_⟩
      rw [integral_mul_const]
      refine (mul_le_mul_of_nonneg_right hh.2 (sq_nonneg _)).trans ?_
      rw [mul_assoc,← exp_nat_mul,← exp_add,Nat.cast_ofNat,
        show 2*1*|z.2|+2*(-2*|z.2|) = -2*|z.2| by ring]
    simp [A,L,weightBox,show ¬ (0 < z.1 ∧ z.1 ≤ (T:ℝ)) from hz,hz]
  apply (integrable_prod_iff mr.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun z => (aux z).1,hi.mono'
    (mr.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable ?_⟩
  filter_upwards [] with z
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simpa only [A,Real.norm_of_nonneg (sq_nonneg _)] using (aux z).2

omit m in
theorem source_eq (ψ : SmoothTest) (B : SolutionField Ω) (r : ℝ≥0) (z : Pt Ω) :
    zeroExtendField (Backward.source ψ r B) z = coeff B z * pulse ψ r z.1 z.2.2 := by
  have eq : z.1.toNNReal ∈ Ioc 0 r ↔ z.1 ∈ Ioc (0:ℝ) r :=
    and_congr Real.toNNReal_pos Real.toNNReal_le_iff_le_coe
  unfold zeroExtendField Backward.source timeWindow coeff pulse
  simp only [eq]
  by_cases hz : z.1 ∈ Ioc (0:ℝ) r
  · rw [ite_eq_left hz.1.le,ite_eq_left hz,Real.coe_toNNReal _ hz.1.le,mul_comm,ite_eq_left hz]
  simp only [hz,ite_false,ite_self,mul_zero]

theorem source_mem (hp : PredictableField F B) (h : SecondBound P B T M 1)
    (ψ : SmoothTest) (hr : r ≤ T) :
    MemLp (zeroExtendField (Backward.source ψ r B)) 2 (noiseMeasure P) := by
  obtain ⟨K,hK⟩ := pulse_bound ψ T
  apply ((box_mem hp h).norm.const_mul K).mono'
    (Backward.predictable hp ψ r).measurable_zeroExtend.aestronglyMeasurable
  filter_upwards [] with z
  rw [source_eq,norm_mul,box,norm_mul,mul_left_comm K]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hw : 0 ≤ weightBox T z.1 z.2.2 := by unfold weightBox; split <;> positivity
  rw [Real.norm_of_nonneg hw]
  exact hK _ ⟨r.property,hr⟩ _ _

end SheTheorem.JointLaw.Forward
