module
public import SheTheorem.WeakExistence.PicardInitial

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}

theorem predictable_drift {H : SolutionField Ω} (h : PredictableField F H) :
    PredictableField F (fun t ω x => driftValue t x H ω) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let Z := ((ℝ≥0 × Ω) × ℝ) × ℝ × ℝ
  have ht : Measurable (fun z : Z => (z.1.1.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp ((predictable_time (F := F)).comp measurable_fst.fst)
  have hk : Measurable (fun z : Z => convolutionKernel z.1.1.1 z.1.2 z.2) :=
    Measurable.ite ((measurableSet_lt measurable_const measurable_snd.fst).inter
      (measurableSet_lt measurable_snd.fst ht))
      (measurable_kernel.comp ((ht.sub measurable_snd.fst).prodMk
        (measurable_fst.snd.sub measurable_snd.snd))) measurable_const
  have hv : Measurable (fun z : Z =>
      H (min z.1.1.1 z.2.1.toNNReal) z.1.1.2 z.2.2) :=
    h.comp (((predictable_min F).comp (measurable_fst.fst.prodMk
      (measurable_real_toNNReal.comp measurable_snd.fst))).prodMk measurable_snd.snd)
  have hi : Measurable (fun z : Z => integrand z.1.1.1 z.1.2 H z.1.1.2 z.2) := by
    convert hk.mul hv using 1
    funext z
    simp only [integrand,convolutionKernel,Pi.mul_apply]
    split
    · next hz =>
      have hl : z.2.1.toNNReal ≤ z.1.1.1 := by
        rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ hz.1.le]
        exact hz.2.le
      rw [min_eq_right hl]
    · simp
  exact hi.stronglyMeasurable.integral_prod_right'.measurable

end SheTheorem.Picard
