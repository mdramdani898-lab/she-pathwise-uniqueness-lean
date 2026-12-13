module
public import SheTheorem.WeakExistence.DriftGap

@[expose] public section
open MeasureTheory Set Real Filter SheTheorem.Moments
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard

variable {Ω : Type*} {T : ℝ≥0} {p q : Site T} {μ ρ D j : ℝ} {H : SolutionField Ω}

def mass (T : ℝ≥0) := 1 + (T:ℝ) * (∫ y : ℝ, exp (-2 * |y|))
theorem mass_pos (T : ℝ≥0) : 0 < mass T :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg T.property (integral_nonneg fun _ => (exp_pos _).le))

def stripWeight (T : ℝ≥0) (j : ℝ) (z : Plane) :=
  (Ioo 0 (T:ℝ)).indicator (fun _ => (1:ℝ)) z.1 * exp (-2 * |z.2-j|)

theorem stripWeight_int (T : ℝ≥0) (j : ℝ) :
    Integrable (stripWeight T j) volume ∧ (∫ z, stripWeight T j z) ≤ mass T := by
  have hi : Integrable ((Ioo 0 (T:ℝ)).indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by simp [Real.volume_Ioo]))
  have hj := (integrable_exp_neg_abs (by norm_num : (0:ℝ)<2)).comp_add_right (-j)
  rw [Measure.volume_eq_prod ℝ ℝ]
  refine ⟨hi.mul_prod hj,?_⟩
  unfold stripWeight mass
  simp only [sub_eq_add_neg]
  rw [integral_prod_mul _ (fun y : ℝ => exp (-2 * |y + -j|)),
    integral_add_right_eq_self (fun y : ℝ => exp (-2*|y|)) (-j),
    integral_indicator measurableSet_Ioo,setIntegral_const,smul_eq_mul,Real.volume_real_Ioo_of_le (NNReal.coe_nonneg T)]
  simp

/-- Cauchy-Schwarz with a spatial weight recentered on each strip. -/
theorem drift_cauchy {ω : Ω} (hi : Integrable (fun z => driftSquare j H q p (z,ω)) volume)
    (hq : Integrable (integrand q.1 q.2 H ω) volume)
    (hp : Integrable (integrand p.1 p.2 H ω) volume) :
    (driftValue q.1 q.2 H ω - driftValue p.1 p.2 H ω)^2 ≤
      mass T * ∫ z, driftSquare j H q p (z,ω) := by
  obtain ⟨hw,he⟩ := stripWeight_int T j
  let f := integrand q.1 q.2 H ω - integrand p.1 p.2 H ω
  let I := ∫ z, f z
  let M := mass T
  have hm : 0 < M := mass_pos _
  have hf : Integrable f volume := hq.sub hp
  have eq (z) : f z = (K q z-K p z)*H z.1.toNNReal ω z.2 := by
    simp only [f,Pi.sub_apply,integrand,K,powerKernel_id,sub_mul]
  have hh := integral_mono ((hf.const_mul (2*I*M)).sub (hw.const_mul (I^2)))
    (hi.const_mul (M^2)) (fun z => by
      have hsq : driftSquare j H q p (z,ω) = exp (2*|z.2-j|)*f z ^ 2 := by
        rw [eq]; rfl
      simp only [Pi.sub_apply,hsq,stripWeight]
      by_cases hz : z.1 ∈ Ioo 0 (T:ℝ)
      · rw [indicator_of_mem hz,one_mul,neg_mul,exp_neg]
        have hx := sq_nonneg (I - M * f z * exp (2*|z.2-j|))
        field_simp
        linarith only [hx]
      · rw [indicator_of_notMem hz,eq,K_vanish q z hz,K_vanish p z hz]
        simp)
  simp only [Pi.sub_apply] at hh
  rw [integral_sub (hf.const_mul _) (hw.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul] at hh
  change 2*I*M*I - _ ≤ _ at hh
  unfold driftValue
  rw [← integral_sub hq hp]
  change I^2 ≤ M * _
  apply le_of_mul_le_mul_left _ hm
  have he' : I^2 * (∫ z, stripWeight T j z) ≤ I^2 * M := mul_le_mul_of_nonneg_left he (sq_nonneg I)
  linarith only [hh,he']

def driftCost (μ : ℝ) (T : ℝ≥0) := √(mass T * gapCost (μ+1) 1 T)

variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (A : Source T) (U : space P F 2 T 0 ρ)

def Source.driftAt (r : Site T) := driftValue r.1 r.2 (A.field U)

theorem Source.drift_strip (hρ : 0 ≤ ρ) (hb : TenBound P T 0 μ D (A.field U))
    (hμ : 0 ≤ μ) (hp : p.2 ∈ Icc j (j+1)) (hq : q.2 ∈ Icc j (j+1)) :
    let Y ω := A.driftAt U q ω - A.driftAt U p ω
    MemLp Y 10 P ∧ lpNorm Y 10 P ≤ driftCost μ T * D * exp (μ * |j|) * modulus q p := by
  have hi := driftSquare_int hb (A.predictable U) hμ hp hq
  obtain ⟨hj,hk⟩ := driftGap_int hμ hp hq D
  obtain ⟨hg,hl⟩ := minkowski_five hi (fun _ => driftSquare_nn ..) hj (hb.drift_rows hμ q p j)
  let Y ω := A.driftAt U q ω - A.driftAt U p ω
  let G ω := ∫ z, driftSquare j (A.field U) q p (z,ω)
  have hd (r : Site T) := A.deterministic_domain U hρ r.1.property r.2
  have hm : AEStronglyMeasurable Y P :=
    (hd q).2.aestronglyMeasurable.sub (hd p).2.aestronglyMeasurable
  have he : ∀ᵐ ω ∂P, ‖Y ω ^ 2‖ ≤ mass T * G ω := by
    filter_upwards [hi.prod_left_ae,(hd q).1,(hd p).1] with ω hw hu hv
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact drift_cauchy hw hu hv
  have hu := hg.const_mul (mass T)
  have hx := of_square_five hm (hu.mono' (hm.pow 2) he)
  have hc : lpNorm (fun ω => Y ω ^ 2) 5 P ≤ lpNorm (fun ω => mass T * G ω) 5 P :=
    ENNReal.toReal_mono hu.ne (eLpNorm_mono_ae_real (hm.pow 2) he)
  rw [norm_scale,abs_of_pos (mass_pos _),(square_ten hx).2] at hc
  have hD := (mul_nonneg (weight_pos ..).le lpNorm_nonneg).trans (hb q).2
  refine ⟨hx,le_of_sq_le_sq ?_ (by unfold driftCost modulus; positivity)⟩
  refine hc.trans ((mul_le_mul_of_nonneg_left (hl.trans hk) (mass_pos _).le).trans_eq ?_)
  unfold driftCost
  rw [mul_pow (_ * exp _),mul_pow (_ * D),mul_pow (√_),sq_sqrt
    (mul_nonneg (mass_pos ..).le (gapCost_pos ..).le)]
  ring

end SheTheorem.Picard
