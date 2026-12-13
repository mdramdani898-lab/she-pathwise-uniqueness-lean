module
public import SheTheorem.WeakExistence.StripTen

@[expose] public section
open MeasureTheory Set Real Filter SheTheorem.Moments
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {p q : Site T} {μ ρ D j : ℝ} {H : SolutionField Ω}

/-- Center the spatial integration weight at the left edge of the strip.
This leaves the exponent multiplying |j| unchanged. -/
def center (j : ℝ) (q : Site T) : Site T := (q.1,q.2-j)

def driftGap (μ D j : ℝ) (q p : Site T) (z : Plane) :=
  (D * exp (μ*|j|))^2 * gap (μ+1) (center j q) (center j p) (z+(0,-j))

theorem driftGap_int (hμ : 0 ≤ μ) (hp : p.2 ∈ Icc j (j+1)) (hq : q.2 ∈ Icc j (j+1))
    (D : ℝ) :
    Integrable (driftGap μ D j q p) volume ∧
    (∫ z, driftGap μ D j q p z) ≤ (D * exp (μ*|j|))^2 * (gapCost (μ+1) 1 T * modulus q p ^ 2) := by
  have h (r : Site T) (hr : r.2 ∈ Icc j (j+1)) :
      (center j r).2 ∈ Icc (0:ℝ) (0+1) := by
    change r.2-j ∈ _
    exact ⟨sub_nonneg.mpr hr.1,by linarith [hr.2]⟩
  let e := MeasurableEquiv.addRight ((0,-j) : Plane)
  have mp : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact (measurePreserving_add_right volume (0:ℝ)).prod (measurePreserving_add_right volume (-j))
  let g := gap (μ+1) (center j q) (center j p)
  change Integrable (fun z => (D * exp (μ*|j|))^2 * g (e z)) volume ∧
    (∫ z, (D * exp (μ*|j|))^2 * g (e z)) ≤ _
  refine ⟨((mp.integrable_comp_emb e.measurableEmbedding).mpr (gap_integrable (μ+1) (center j q) (center j p))).const_mul ((D * exp (μ*|j|))^2),?_⟩
  rw [integral_const_mul,mp.integral_comp e.measurableEmbedding g]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [g,modulus,center,sub_sub_sub_cancel_right,abs_zero,mul_zero,exp_zero,one_pow,mul_one]
    using strip_gap (μ := μ+1) (by positivity) (h p hp) (h q hq)

def driftSquare (j : ℝ) (H : SolutionField Ω) (q p : Site T) (v : Plane × Ω) :=
  exp (2*|v.1.2-j|) * diffEnergy H q p v

omit m in
theorem driftSquare_nn (j : ℝ) (H : SolutionField Ω) (q p : Site T) (v : Plane × Ω) :
    0 ≤ driftSquare j H q p v := mul_nonneg (exp_pos _).le (sq_nonneg _)

omit [IsProbabilityMeasure P] in
theorem TenBound.drift_rows (hb : TenBound P T 0 μ D H) (hμ : 0 ≤ μ) (q p : Site T)
    (j : ℝ) (z : Plane) :
    let X ω := driftSquare j H q p (z,ω)
    MemLp X 5 P ∧ lpNorm X 5 P ≤ driftGap μ D j q p z := by
  obtain ⟨hi,he⟩ := hb.diff_rows q p z
  refine ⟨hi.const_mul (exp (2*|z.2-j|)),?_⟩
  simp only [driftSquare,norm_scale,abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans ?_
  have hk (r : Site T) : K (center j r) (z+(0,-j)) = K r z := by
    simp [K,center,delayedConvolutionKernel,convolutionKernel,← sub_eq_add_neg]
  simp only [driftGap,gap,hk,Prod.snd_add,← sub_eq_add_neg]
  have ht : |z.2| ≤ |j| + |z.2-j| := by
    simpa only [add_sub_cancel] using abs_add_le j (z.2-j)
  have hh : exp (2*|z.2-j|) * exp (2*μ*|z.2|) ≤
      exp (μ*|j|)^2 * exp (2*(μ+1)*|z.2-j|) := by
    rw [sq,← exp_add,← exp_add,← exp_add,exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left ht hμ]
  convert mul_le_mul_of_nonneg_left hh (sq_nonneg (D*(K q z-K p z))) using 1 <;> ring

theorem driftSquare_int (hb : TenBound P T 0 μ D H) (hh : PredictableField F H)
    (hμ : 0 ≤ μ) (hp : p.2 ∈ Icc j (j+1)) (hq : q.2 ∈ Icc j (j+1)) :
    Integrable (driftSquare j H q p) (volume.prod P) := by
  have hk (r : Site T) : Measurable (K r) := measurable_delayedConvolutionKernel ..
  have hm : Measurable (driftSquare j H q p) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul
      (continuous_abs.measurable.comp (measurable_fst.snd.sub measurable_const)))).mul
      ((((hk q).sub (hk p)).comp measurable_fst).mul (measurable_input hh) |>.pow_const 2)
  have hv := hb.drift_rows hμ q p j
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun z => (hv z).1.integrable (by norm_num),?_⟩
  apply (driftGap_int hμ hp hq D).1.mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
    ← lpNorm_one_eq_integral_norm (hv z).1.aestronglyMeasurable]
  exact le_trans (ENNReal.toReal_mono (hv z).1.ne
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 5))) (hv z).2

end SheTheorem.Picard
