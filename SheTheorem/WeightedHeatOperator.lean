module
public import SheTheorem.WeightedHeatL2

@[expose] public section
open MeasureTheory Set Filter Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.WeightedConvolution

abbrev Space (a : ℝ) := Lp ℝ 2 (spatialMeasure a)

theorem volume_ac (a : ℝ) : (volume : Measure ℝ) ≪ spatialMeasure a :=
  withDensity_absolutelyContinuous'
    (continuous_stabilityWeight a).measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (stabilityWeight_pos a x)).ne')

variable {a t : ℝ}

theorem heat_congr (ht : 0 < t) {f g : ℝ → ℝ} (h : f =ᵐ[spatialMeasure a] g) (x : ℝ) :
    heatAverage f t x = heatAverage g t x := by
  rw [heatAverage_eq_sub _ ht,heatAverage_eq_sub _ ht]
  apply integral_congr_ae
  filter_upwards [(volume_ac a).ae_eq h] with y hy
  rw [hy]

def heatAction (ha : 0 ≤ a) (ht : 0 ≤ t) (f : Space a) : Space a :=
  (heatAverage_L2 ha ht (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).1.toLp _

private theorem act_ae (ha : 0 ≤ a) (ht : 0 ≤ t) (f : Space a) :
    (heatAction ha ht f : ℝ → ℝ) =ᵐ[spatialMeasure a] heatAverage f t :=
  MemLp.coeFn_toLp _

def heatLinear (ha : 0 ≤ a) (ht : 0 ≤ t) : Space a →ₗ[ℝ] Space a where
  toFun := heatAction ha ht
  map_add' f g := by
    apply Lp.ext
    have h := (volume_ac a).ae_eq (Lp.coeFn_add f g)
    rcases ht.eq_or_lt with e|hp
    · subst t
      filter_upwards [act_ae ha le_rfl (f+g),act_ae ha le_rfl f,act_ae ha le_rfl g,
        Lp.coeFn_add (heatAction ha le_rfl f) (heatAction ha le_rfl g), Lp.coeFn_add f g] with x h₁ h₂ h₃ h₄ h₅
      simp only [h₄,Pi.add_apply,h₁,h₂,h₃,heatAverage_zero,h₅]
    have hf := (heatAverage_L2_pos ha hp (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).1
    have hg := (heatAverage_L2_pos ha hp (Lp.stronglyMeasurable g).measurable (Lp.memLp g)).1
    filter_upwards [act_ae ha ht (f+g),act_ae ha ht f,act_ae ha ht g,
      Lp.coeFn_add (heatAction ha ht f) (heatAction ha ht g),hf,hg] with x h₁ h₂ h₃ h₄ hi hj
    rw [h₁,h₄,Pi.add_apply,h₂,h₃,heatAverage_eq_sub _ hp,heatAverage_eq_sub _ hp,
      heatAverage_eq_sub _ hp,← integral_add hi hj]
    apply integral_congr_ae
    filter_upwards [h] with z hz
    rw [hz,Pi.add_apply,mul_add]
  map_smul' c f := by
    change heatAction ha ht (c • f) = c • heatAction ha ht f
    apply Lp.ext
    filter_upwards [act_ae ha ht (c • f),act_ae ha ht f,Lp.coeFn_smul c (heatAction ha ht f),
      Lp.coeFn_smul c f] with x h₁ h₂ h₃ h₄
    rw [h₁,h₃,Pi.smul_apply,h₂,smul_eq_mul]
    rcases ht.eq_or_lt with e|hp
    · subst t; rw [heatAverage_zero,heatAverage_zero,h₄,Pi.smul_apply,smul_eq_mul]
    rw [heatAverage_eq_sub _ hp,heatAverage_eq_sub _ hp,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [(volume_ac a).ae_eq (Lp.coeFn_smul c f)] with z hz
    rw [hz,Pi.smul_apply,smul_eq_mul,mul_left_comm]

/-- Heat flow on the weighted spatial Hilbert space. -/
def heatOp (ha : 0 ≤ a) (ht : 0 ≤ t) : Space a →L[ℝ] Space a :=
  (heatLinear ha ht).mkContinuous (√(exp (a^2*t/2))) (by
    intro f
    have h := (heatAverage_L2 ha ht (Lp.stronglyMeasurable f).measurable (Lp.memLp f))
    change ‖h.1.toLp _‖ ≤ _
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_toLp_sq,mul_pow,Real.sq_sqrt (exp_pos _).le]
    have he := norm_toLp_sq (Lp.memLp f)
    rw [Lp.toLp_coeFn] at he
    rw [he]
    exact h.2)

theorem heatOp_ae (ha : 0 ≤ a) (ht : 0 ≤ t) (f : Space a) :
    (heatOp ha ht f : ℝ → ℝ) =ᵐ[spatialMeasure a] heatAverage f t :=
  act_ae ha ht f

theorem heatOp_zero (ha : 0 ≤ a) (f : Space a) : heatOp ha le_rfl f = f := by
  apply Lp.ext
  simpa only [show heatAverage f 0 = f from funext (heatAverage_zero f)] using heatOp_ae ha le_rfl f

theorem heatOp_row (ha : 0 ≤ a) (ht : 0 ≤ t) (f : Space a) {g : ℝ → ℝ}
    (h : (f : ℝ → ℝ) =ᵐ[spatialMeasure a] g) :
    (heatOp ha ht f : ℝ → ℝ) =ᵐ[spatialMeasure a] heatAverage g t := by
  rcases ht.eq_or_lt with e|hp
  · subst t
    rwa [heatOp_zero,show heatAverage g 0 = g from funext (heatAverage_zero g)]
  exact (heatOp_ae ha ht f).trans (Eventually.of_forall (heat_congr hp h))

end SheTheorem.WeightedConvolution
