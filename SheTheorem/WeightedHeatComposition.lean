module

public import SheTheorem.WeightedHeatOperator
public import SheTheorem.TemperedHeatKernel

@[expose] public section
open MeasureTheory Set Filter Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.WeightedConvolution

variable {a t u : ℝ}

theorem heatAverage_add_at (ht : 0 < t) (hu : 0 < u) {f : ℝ → ℝ} (hm : Measurable f)
    (x : ℝ) (hi : Integrable (fun y => heatKernel (t+u) (x-y) * f y)) :
    heatAverage (heatAverage f u) t x = heatAverage f (t+u) x := by
  let k (p : ℝ × ℝ) := heatKernel t (x-p.1) * heatKernel u (p.1-p.2) * f p.2
  have hk : Measurable k :=
    (((continuous_heatKernel ht).measurable.comp (measurable_const.sub measurable_fst)).mul
      ((continuous_heatKernel hu).measurable.comp (measurable_fst.sub measurable_snd))).mul
        (hm.comp measurable_snd)
  have hki : Integrable k (volume.prod volume) := by
    apply (integrable_prod_iff' hk.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun y =>
      (integrable_heatKernel_mul_heatKernel ht hu x y).mul_const (f y),?_⟩
    simp only [k,norm_mul,Real.norm_of_nonneg (heatKernel_nonneg _ _),
      integral_mul_const,integral_heatKernel_mul_heatKernel ht hu]
    simpa only [norm_mul,Real.norm_of_nonneg (heatKernel_nonneg _ _)] using hi.norm
  calc
    _ = ∫ z, k z ∂volume.prod volume := by
      rw [integral_prod _ hki,heatAverage_eq_sub _ ht]
      simp only [k,heatAverage_eq_sub _ hu,mul_assoc,integral_const_mul]
    _ = _ := by
      rw [integral_prod_symm _ hki,heatAverage_eq_sub _ (add_pos ht hu)]
      simp only [k,integral_mul_const,integral_heatKernel_mul_heatKernel ht hu]

theorem heatOp_add (ha : 0 ≤ a) (ht : 0 ≤ t) (hu : 0 ≤ u) (f : Space a) :
    heatOp ha ht (heatOp ha hu f) = heatOp ha (add_nonneg ht hu) f := by
  rcases ht.eq_or_lt with h|hp
  · subst t; simp [heatOp_zero]
  rcases hu.eq_or_lt with h|hq
  · subst u; simp [heatOp_zero]
  have hm := (Lp.stronglyMeasurable f).measurable
  apply Lp.ext
  filter_upwards [heatOp_row ha ht _ (heatOp_ae ha hu f), heatOp_ae ha (add_nonneg ht hu) f,
    (heatAverage_L2_pos ha (add_pos hp hq) hm (Lp.memLp f)).1] with x hx hy hi
  exact hx.trans ((heatAverage_add_at hp hq hm x hi).trans hy.symm)

theorem ctem_mem (ha : 0 < a) (f : CTem) : MemLp (fun x => f x) 2 (spatialMeasure a) := by
  let b : PositiveExponent := ⟨a/4,by positivity⟩
  obtain ⟨C,hC⟩ := f.bounded b
  have hm : Measurable (fun x => f x) := f.toContinuousMap.continuous.measurable
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable,spatial_integrable_iff]
  apply ((integrable_exp_neg_abs (half_pos ha)).mul_const (C^2)).mono'
    ((continuous_stabilityWeight a).measurable.mul (hm.pow_const 2)).aestronglyMeasurable
  filter_upwards [] with x
  rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg (stabilityWeight_pos _ _).le (sq_nonneg _))]
  apply le_trans (mul_le_mul_of_nonneg_right (stabilityWeight_le ha.le x) (sq_nonneg _))
  have he : exp (-a * |x|) = exp (-(a/2)*|x|) * temWeight b x ^ 2 := by
    unfold temWeight
    rw [sq,← exp_add,← exp_add]
    dsimp only [b]; congr 1; ring
  rw [he,mul_assoc,← sq_abs (f x),← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (exp_pos _).le (abs_nonneg _)) (hC x) 2) (exp_pos _).le

def initialClass (ha : 0 < a) (f : CTem) : Space a := (ctem_mem ha f).toLp _

theorem initialClass_heat (ha : 0 < a) (ht : 0 ≤ t) (f : CTem) :
    (heatOp ha.le ht (initialClass ha f) : ℝ → ℝ) =ᵐ[spatialMeasure a]
      heatAverage (fun x => f x) t := heatOp_row ha.le ht _ (ctem_mem ha f).coeFn_toLp

end SheTheorem.WeightedConvolution
