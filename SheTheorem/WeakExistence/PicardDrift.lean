module
public import SheTheorem.WeakExistence.PicardDiffusion

@[expose] public section
open MeasureTheory Set
open scoped NNReal
noncomputable section
namespace SheTheorem.Picard

theorem kernel_nonneg (r x : ℝ) (z : ℝ × ℝ) : 0 ≤ convolutionKernel r x z := by
  unfold convolutionKernel
  split
  · exact heatKernel_nonneg _ _
  · exact le_rfl

/-- An exponential tilt of the space-time drift kernel. -/
theorem drift_tilt (r : ℝ≥0) (x a : ℝ) :
    Integrable (fun z => convolutionKernel r x z * Real.exp (a*z.2)) volume ∧
    (∫ z, convolutionKernel r x z * Real.exp (a*z.2)) ≤
      Real.exp (a*x + a^2*r/2) * r := by
  let g := fun z => convolutionKernel r x z * Real.exp (a*z.2)
  have hm : Measurable g := (measurable_convolutionKernel r x).mul
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd))
  have hn (z : ℝ × ℝ) : 0 ≤ g z := mul_nonneg (kernel_nonneg _ _ _) (Real.exp_pos _).le
  let M := Real.exp (a*x + a^2*r/2)
  let J := Ioo 0 (r : ℝ)
  have hslice (t : ℝ) : Integrable (fun y => g (t,y)) volume ∧
      (∫ y, g (t,y)) ≤ J.indicator (fun _ => M) t := by
    by_cases ht : 0 < t ∧ t < (r : ℝ)
    · rw [indicator_of_mem (show t ∈ J from ht)]
      simp only [g, convolutionKernel, ite_eq_left ht]
      obtain ⟨hi,he⟩ := heatKernel_exp_tilt (sub_pos.mpr ht.2) a x
      refine ⟨hi, he.trans_le (Real.exp_le_exp.mpr ?_)⟩
      nlinarith [mul_nonneg (sq_nonneg a) ht.1.le]
    · simp [g, convolutionKernel, ht, indicator_of_notMem (show t ∉ J from ht)]
  have hb : Integrable (J.indicator (fun _ => M)) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const (by simp [Real.volume_Ioo]))
  have hi : Integrable (fun t => ∫ y, g (t,y)) volume := by
    apply hb.mono' hm.aestronglyMeasurable.integral_prod_right'
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun y => hn (t,y))]
    exact (hslice t).2
  rw [Measure.volume_eq_prod ℝ ℝ]
  have hg : Integrable g (volume.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun t => (hslice t).1, ?_⟩
    simp only [Real.norm_of_nonneg (hn _)]
    exact hi
  refine ⟨hg, ?_⟩
  rw [integral_prod _ hg]
  refine (integral_mono hi hb (fun t => (hslice t).2)).trans_eq ?_
  rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul]
  simp [M, Real.volume_real_Ioo, mul_comm]

theorem drift_kernel (r : ℝ≥0) (x : ℝ) : Integrable (convolutionKernel r x) volume ∧
    (∫ z, convolutionKernel r x z) ≤ (r : ℝ) := by
  simpa using drift_tilt r x 0

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {T r : ℝ≥0} {μ D : ℝ} {H : SolutionField Ω}

def density (r : ℝ≥0) (x : ℝ) (H : SolutionField Ω) (z : (ℝ × ℝ) × Ω) :=
  convolutionKernel r x z.1 * H z.1.1.toNNReal z.2 z.1.2 ^ 2

omit [IsProbabilityMeasure P] in
theorem measurable_input (h : PredictableField F H) :
    Measurable (fun z : (ℝ × ℝ) × Ω => H z.1.1.toNNReal z.2 z.1.2) := by
  have ht : Measurable (fun z : (ℝ × ℝ) × Ω => z.1.1.toNNReal) :=
    measurable_real_toNNReal.comp measurable_fst.fst
  have hp := (ht.prodMk measurable_snd).mono le_rfl (predictable_le_ambient F)
  exact h.comp (hp.prodMk measurable_fst.snd)

theorem density_estimate (h : PredictableField F H) (he : Envelope P T μ D H)
    (hD : 0 ≤ D) (hr : r ≤ T) (x : ℝ) :
    Integrable (density r x H) (volume.prod P) ∧
    (∫ z, density r x H z ∂volume.prod P) ≤
      D * ((Real.exp (2*μ*x + (2*μ)^2*r/2) + Real.exp (-(2*μ)*x + (2*μ)^2*r/2)) * r) := by
  let g := density r x H
  let f (a : ℝ) (z : ℝ × ℝ) := convolutionKernel r x z * Real.exp (a*z.2)
  have hp := drift_tilt r x (2*μ)
  have hm := drift_tilt r x (-(2*μ))
  have hb : Integrable (fun z => D * (f (2*μ) z + f (-(2*μ)) z)) volume :=
    (hp.1.add hm.1).const_mul _
  have hmg : Measurable g :=
    ((measurable_convolutionKernel r x).comp measurable_fst).mul ((measurable_input h).pow_const 2)
  have hg (z : (ℝ × ℝ) × Ω) : 0 ≤ g z :=
    mul_nonneg (kernel_nonneg _ _ _) (sq_nonneg _)
  have hs (z : ℝ × ℝ) : Integrable (fun ω => g (z,ω)) P ∧
      (∫ ω, g (z,ω) ∂P) ≤ D * (f (2*μ) z + f (-(2*μ)) z) := by
    by_cases hz : 0 < z.1 ∧ z.1 < (r : ℝ)
    · have ht : z.1.toNNReal ≤ T := by
        apply le_trans _ hr
        change (z.1.toNNReal : ℝ) ≤ (r : ℝ)
        rw [Real.coe_toNNReal _ hz.1.le]; exact hz.2.le
      obtain ⟨hi, hle⟩ := he _ ht z.2
      refine ⟨hi.const_mul (convolutionKernel r x z), ?_⟩
      simp only [g, density, f]
      rw [integral_const_mul, ← mul_add, mul_left_comm D]
      apply mul_le_mul_of_nonneg_left _ (kernel_nonneg _ _ _)
      refine hle.trans (mul_le_mul_of_nonneg_left ?_ hD)
      rcases le_total 0 z.2 with hy|hy
      · rw [abs_of_nonneg hy]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_nonpos hy, mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    · simp [g, density, f, convolutionKernel, hz]
  have hi : Integrable (fun z => ∫ ω, g (z,ω) ∂P) volume := by
    apply hb.mono' hmg.aestronglyMeasurable.integral_prod_right'
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun ω => hg (z,ω))]
    exact (hs z).2
  have hi' : Integrable g (volume.prod P) := by
    refine (integrable_prod_iff hmg.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun z => (hs z).1, ?_⟩
    simp only [Real.norm_of_nonneg (hg _)]
    exact hi
  refine ⟨hi', ?_⟩
  rw [integral_prod _ hi']
  refine (integral_mono hi hb (fun z => (hs z).2)).trans ?_
  unfold f
  rw [integral_const_mul, integral_add hp.1 hm.1, add_mul]
  have hn := hm.2
  rw [neg_sq] at hn
  exact mul_le_mul_of_nonneg_left (add_le_add hp.2 hn) hD

def integrand (r : ℝ≥0) (x : ℝ) (H : SolutionField Ω) (ω : Ω) (z : ℝ × ℝ) :=
  convolutionKernel r x z * H z.1.toNNReal ω z.2

def driftValue (r : ℝ≥0) (x : ℝ) (H : SolutionField Ω) (ω : Ω) :=
  ∫ z, integrand r x H ω z

omit [IsProbabilityMeasure P] in
theorem measurable_integrand (h : PredictableField F H) (r : ℝ≥0) (x : ℝ) :
    Measurable (fun p : Ω × (ℝ × ℝ) => integrand r x H p.1 p.2) :=
  ((measurable_convolutionKernel r x).comp measurable_snd).mul
    ((measurable_input h).comp measurable_swap)

omit [IsProbabilityMeasure P] in
theorem drift_jensen (h : PredictableField F H) {x : ℝ} {ω : Ω}
    (hi : Integrable (fun z => density r x H (z,ω)) volume) :
    Integrable (integrand r x H ω) volume ∧
    driftValue r x H ω ^ 2 ≤ r * ∫ z, density r x H (z,ω) := by
  obtain ⟨hk, hk'⟩ := drift_kernel r x
  have hm : Measurable (integrand r x H ω) :=
    (measurable_integrand h r x).comp (measurable_const.prodMk measurable_id)
  have hf : Integrable (integrand r x H ω) volume := by
    apply (hk.add hi).mono' hm.aestronglyMeasurable
    refine ae_of_all _ fun z => ?_
    simp only [integrand, density, Pi.add_apply, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (kernel_nonneg _ _ _)]
    have hb (a : ℝ) : |a| ≤ 1 + a ^ 2 := by
      nlinarith [sq_nonneg (|a| - 1), sq_abs a]
    simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left
      (hb (H z.1.toNNReal ω z.2)) (kernel_nonneg r x z)
  refine ⟨hf, ?_⟩
  rcases eq_or_lt_of_le (show (0:ℝ) ≤ r from r.property) with hr|hr
  · have hr0 : r = 0 := Subtype.ext hr.symm
    subst r
    have hz (z : ℝ × ℝ) : convolutionKernel 0 x z = 0 :=
      ite_eq_right (fun hp => lt_asymm hp.1 hp.2)
    simp [driftValue, integrand, hz]
  let I := driftValue r x H ω
  have hm' := integral_mono ((hf.const_mul (2 * I * (r : ℝ))).sub (hk.const_mul (I^2)))
    (hi.const_mul ((r : ℝ)^2)) (fun z => by
      simp only [Pi.sub_apply, integrand, density]
      have hh := mul_nonneg (kernel_nonneg r x z)
        (sq_nonneg (I - (r : ℝ) * H z.1.toNNReal ω z.2))
      linarith only [hh])
  simp only [Pi.sub_apply] at hm'
  rw [integral_sub (hf.const_mul _) (hk.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul] at hm'
  change 2 * I * (r : ℝ) * I - _ ≤ _ at hm'
  apply le_of_mul_le_mul_left _ hr
  change (r : ℝ) * I^2 ≤ _
  have haux := mul_le_mul_of_nonneg_left hk' (sq_nonneg I)
  linarith! only [hm', haux]

theorem drift_estimate (h : PredictableField F H) (he : Envelope P T μ D H)
    (hD : 0 ≤ D) (hr : r ≤ T) (x : ℝ) :
    (∀ᵐ ω ∂P, Integrable (integrand r x H ω) volume) ∧
    MemLp (driftValue r x H) 2 P ∧
    (∫ ω, driftValue r x H ω ^ 2 ∂P) ≤
      r * (D * ((Real.exp (2*μ*x + (2*μ)^2*r/2) + Real.exp (-(2*μ)*x + (2*μ)^2*r/2)) * r)) := by
  obtain ⟨hi, hb⟩ := density_estimate h he hD hr x
  have hm : Measurable (driftValue r x H) :=
    (measurable_integrand h r x).stronglyMeasurable.integral_prod_right'.measurable
  have ha := hi.prod_left_ae.mono fun ω hω => drift_jensen h hω
  have hJ := hi.integral_prod_right.const_mul (r : ℝ)
  have hs : Integrable (fun ω => driftValue r x H ω ^ 2) P := by
    apply hJ.mono' (hm.pow_const 2).aestronglyMeasurable
    filter_upwards [ha] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hω.2
  refine ⟨ha.mono fun _ hω => hω.1,
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hs,
    (integral_mono_ae hs hJ (ha.mono fun _ hω => hω.2)).trans ?_⟩
  rw [integral_const_mul, ← integral_prod_symm _ hi]
  exact mul_le_mul_of_nonneg_left hb r.property

variable (A : Source T) (U V : space P F 2 T 0 μ)

theorem Source.deterministic_domain (hμ : 0 ≤ μ) (hr : r ≤ T) (x : ℝ) :
    (∀ᵐ ω ∂P, Integrable (integrand r x (A.field U) ω) volume) ∧
    MemLp (driftValue r x (A.field U)) 2 P := by
  have h := drift_estimate (A.predictable U) (A.envelope U hμ) (by positivity) hr x
  exact ⟨h.1,h.2.1⟩

def Source.deterministic (hμ : 0 ≤ μ) (hr : r ≤ T) (x : ℝ) : Lp ℝ 2 P :=
  (A.deterministic_domain U hμ hr x).2.toLp _

theorem Source.deterministic_sub (hμ : 0 ≤ μ) (hr : r ≤ T) (x : ℝ) :
    (⇑(A.deterministic U hμ hr x - A.deterministic V hμ hr x)) =ᵐ[P]
      driftValue r x (A.field U - A.field V) := by
  have hu := A.deterministic_domain U hμ hr x
  have hv := A.deterministic_domain V hμ hr x
  unfold deterministic
  filter_upwards [Lp.coeFn_sub (hu.2.toLp _) (hv.2.toLp _), hu.2.coeFn_toLp,
    hv.2.coeFn_toLp, hu.1, hv.1] with ω e eu ev h₁ h₂
  simp only [e, Pi.sub_apply, eu, ev, driftValue, ← integral_sub h₁ h₂]
  simp only [integrand, Pi.sub_apply, mul_sub]

theorem Source.deterministic_sq_le (hμ : 0 ≤ μ) (hr : r ≤ T) (x : ℝ) :
    Real.exp (-μ*|x|)^2 * ‖A.deterministic U hμ hr x - A.deterministic V hμ hr x‖^2 ≤
      2 * Real.exp (2*μ^2 * r) * (r : ℝ)^2 * A.lip^2 * ‖U - V‖^2 := by
  have he := (drift_estimate (A.predictable_sub U V) (A.difference_envelope U V)
    (by positivity) hr x).2.2
  have heq : ‖A.deterministic U hμ hr x - A.deterministic V hμ hr x‖ ^ 2 =
      ∫ ω, driftValue r x (A.field U - A.field V) ω ^ 2 ∂P := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [A.deterministic_sub U V hμ hr x] with ω e
    rw [e]
    simp [sq]
  rw [heq]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  have h1 : Real.exp (-μ*|x|)^2 * Real.exp (2*μ*x + (2*μ)^2*r/2) ≤ Real.exp (2*μ^2*r) := by
    rw [sq (Real.exp _), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self x) hμ]
  have h2 : Real.exp (-μ*|x|)^2 * Real.exp (-(2*μ)*x + (2*μ)^2*r/2) ≤ Real.exp (2*μ^2*r) := by
    rw [sq (Real.exp _), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs x) hμ]
  have h := mul_le_mul_of_nonneg_right (add_le_add h1 h2)
    (show 0 ≤ (r : ℝ)^2 * A.lip^2 * ‖U - V‖^2 by positivity)
  convert h using 1 <;> ring

end SheTheorem.Picard
