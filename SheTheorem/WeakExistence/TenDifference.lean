module
public import SheTheorem.WeakExistence.UniformTen

@[expose] public section
open MeasureTheory Set Filter Topology SheTheorem.Moments
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {μ ρ D : ℝ}

def gap (μ : ℝ) (q p : Site T) (z : Plane) := (K q z - K p z)^2 * Real.exp (2*μ*|z.2|)

theorem abs_tilt (q : Site T) (μ : ℝ) :
    Integrable (fun z => K q z ^ 2 * Real.exp (2*μ*|z.2|)) volume := by
  have h (a : ℝ) : Integrable (fun z => K q z ^ 2 * Real.exp (a*z.2)) volume :=
    (delayedConvolutionKernel_exp_tilt le_rfl q.1.val.property q.2 a).1
  have hm : Measurable (K q) := measurable_delayedConvolutionKernel _ _ _
  refine ((h (2*μ)).add (h (-(2*μ)))).mono'
    (((hm.pow_const 2).mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul (continuous_abs.measurable.comp measurable_snd)))).aestronglyMeasurable) ?_
  filter_upwards with z
  simp only [Pi.add_apply,Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  rcases le_total 0 z.2 with he|he
  · rw [abs_of_nonneg he]; exact le_add_of_nonneg_right (by positivity)
  rw [abs_of_nonpos he,mul_neg,← neg_mul]
  exact le_add_of_nonneg_left (by positivity)

theorem gap_integrable (μ : ℝ) (q p : Site T) : Integrable (gap μ q p) volume := by
  have hm (q : Site T) : Measurable (K q) := measurable_delayedConvolutionKernel _ _ _
  have hg : Measurable (gap μ q p) := (((hm q).sub (hm p)).pow_const 2).mul
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (continuous_abs.measurable.comp measurable_snd)))
  refine (((abs_tilt q μ).add (abs_tilt p μ)).const_mul 2).mono' hg.aestronglyMeasurable ?_
  filter_upwards with z
  simp only [gap,Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),Pi.add_apply]
  rw [← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (K q z + K p z)]) (Real.exp_pos _).le

omit [IsProbabilityMeasure P] in
theorem TenBound.diff_rows {H : SolutionField Ω} (hb : TenBound P T 0 μ D H)
    (q p : Site T) (z : Plane) :
    let X ω := diffEnergy H q p (z,ω)
    MemLp X 5 P ∧ lpNorm X 5 P ≤ D^2 * gap μ q p z := by
  by_cases hs : 0 < z.1 ∧ z.1 < (T:ℝ)
  · have ht : z.1.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2.le
    let r : Site T := (⟨z.1.toNNReal,ht⟩,z.2)
    have hx := hb r
    obtain ⟨hy,he⟩ := square_ten hx.1
    simp only [diffEnergy,mul_pow]
    refine ⟨hy.const_mul _,?_⟩
    rw [norm_scale,abs_of_nonneg (sq_nonneg _),he,gap,mul_left_comm (D^2)]
    have hh := pow_le_pow_left₀ lpNorm_nonneg ((le_div_iff₀' (weight_pos 0 μ r)).mpr hx.2) 2
    refine mul_le_mul_of_nonneg_left (hh.trans_eq ?_) (sq_nonneg _)
    change major 0 μ D z.1.toNNReal z.2 ^ 2 = _
    simp [major_sq]
  simp [gap,diffEnergy,K_vanish q z hs,K_vanish p z hs]

variable [F.IsRightContinuous] [F.IsComplete P]
    (A : Source T) (U : space P F 2 T 0 ρ) (W : WhiteNoise P F) (hμ : 0 ≤ ρ)

/-- Both observations use the same white noise. This bound handles changes
of either space or time and retains the singular deterministic kernel. -/
theorem Source.ten_difference (hb : TenBound P T 0 μ D (A.field U)) (q p : Site T) :
    let Y ω := A.Y U W hμ q ω - A.Y U W hμ p ω
    MemLp Y 10 P ∧ lpNorm Y 10 P ^ 2 ≤ walshCost * (D^2 * ∫ z, gap μ q p z) := by
  let X (r : Site T) := heatIntegrand (A.field U) 0 r.1.val r.2
  have hp (r : Site T) : PredictableField F (X r) := (A.predictable U).heatIntegrand ..
  have hm (r : Site T) := (heatDomain_iff_memLp (A.predictable U)).mp
    (A.domain U hμ r.1.property r.2)
  have hsub : PredictableField F (X q - X p) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact (hp q).sub (hp p)
  have e : zeroExtendField (X q - X p) = zeroExtendField (X q) - zeroExtendField (X p) := by
    funext z
    simp only [zeroExtendField,Pi.sub_apply]
    split <;> simp
  have hd : MemLp (zeroExtendField (X q - X p)) 2 (volume.prod (P.prod volume)) := by
    rw [e]; exact (hm q).sub (hm p)
  have hw : timeWindow 0 T (X q - X p) = X q - X p := by
    have h (r : Site T) : timeWindow 0 T (X r) = X r := heat_window r.1.property _
    funext t ω y
    conv_rhs => rw [← h q,← h p]
    simp only [timeWindow,Pi.sub_apply]
    split <;> simp
  have he (z : Plane) (ω : Ω) :
      diffEnergy (A.field U) q p (z,ω) = zeroExtendField (X q - X p) (z.1,ω,z.2)^2 := by
    rw [e,Pi.sub_apply]
    simp only [X,heat_row,diffEnergy,K,powerKernel_id,sub_mul]
  have hv := walsh_density W hsub hd hw (A.diffEnergy_eq U W hμ q p).1 he
    ((gap_integrable μ q p).const_mul (D^2)) (hb.diff_rows q p)
  have heq : predictableIntegral W hsub hd = A.Y U W hμ q - A.Y U W hμ p := by
    unfold Y noise stochasticConvolution predictableIntegral
    rw [← map_sub]
    apply congrArg (closureIntegral W)
    apply Subtype.ext
    change hd.toLp _ = (hm q).toLp _ - (hm p).toLp _
    rw [← MemLp.toLp_sub]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z => congrFun e z)
  simp only [heq,integral_const_mul] at hv
  have hh := Lp.coeFn_sub (A.Y U W hμ q) (A.Y U W hμ p)
  exact ⟨hv.1.ae_eq hh,(congrArg (fun b : ℝ => b^2) (norm_congr (p := 10) hh)).symm.le.trans hv.2⟩

end SheTheorem.Picard
