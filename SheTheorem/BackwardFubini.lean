module
public import SheTheorem.BackwardIdentity

@[expose] public section
open Topology Filter MeasureTheory Set Real
open scoped NNReal
noncomputable section
namespace SheTheorem.Backward
variable {A t : ℝ} {κ : PositiveExponent} {T : ℝ≥0} {g : ℝ → ℝ}

private def tilt (A : ℝ) (κ : PositiveExponent) (T : ℝ≥0) (x : ℝ) :=
  A * (exp (κ.val*x + κ.val^2*T/2) + exp (-κ.val*x + (-κ.val)^2*T/2))

private theorem tilt_int (φ : SmoothTest) (A : ℝ) (κ : PositiveExponent) (T : ℝ≥0) :
    Integrable (fun x => tilt A κ T x * ‖φ x‖) :=
  ((show Continuous (tilt A κ T) by unfold tilt; fun_prop).mul
    φ.smooth.continuous.norm).integrable_of_hasCompactSupport
      (φ.compact.norm.mul_left (f := tilt A κ T))

private theorem tilt_bound (hm : Measurable g)
    (hg : ∀ x, ‖g x‖ ≤ A * exp (κ.val*|x|)) (ht : 0 < t) (hT : t ≤ T) (x : ℝ) :
    Integrable (fun y => heatKernel t (x-y) * g y) ∧
    (∫ y, ‖heatKernel t (x-y) * g y‖) ≤ tilt A κ T x := by
  have ha : 0 ≤ A := by simpa using (norm_nonneg _).trans (hg 0)
  have h₁ := heatKernel_exp_tilt ht κ.val x
  have h₂ := heatKernel_exp_tilt ht (-κ.val) x
  let G (y : ℝ) := A * (heatKernel t (x-y)*exp (κ.val*y) + heatKernel t (x-y)*exp (-κ.val*y))
  have hi : Integrable G := (h₁.1.add h₂.1).const_mul A
  have hb (y : ℝ) : ‖heatKernel t (x-y) * g y‖ ≤ G y := by
    have he : exp (κ.val*|y|) ≤ exp (κ.val*y)+exp (-κ.val*y) := by
      rcases le_total 0 y with h|h
      · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (exp_pos _).le
      rw [abs_of_nonpos h,mul_neg,← neg_mul]
      exact le_add_of_nonneg_left (exp_pos _).le
    rw [norm_mul,Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    unfold G
    rw [← mul_add,mul_left_comm A]
    exact mul_le_mul_of_nonneg_left ((hg y).trans (mul_le_mul_of_nonneg_left he ha))
      (heatKernel_nonneg _ _)
  have hj : Integrable (fun y => heatKernel t (x-y) * g y) :=
    hi.mono' ((((continuous_heatKernel ht).comp (continuous_const.sub continuous_id')).measurable.mul
      hm).aestronglyMeasurable) (Eventually.of_forall hb)
  refine ⟨hj,(integral_mono hj.norm hi hb).trans ?_⟩
  unfold G tilt
  rw [integral_const_mul,integral_add h₁.1 h₂.1,h₁.2,h₂.2]
  gcongr

theorem heat_pair (φ : SmoothTest) (hm : Measurable g)
    (hg : ∀ x, ‖g x‖ ≤ A * exp (κ.val*|x|)) (ht : 0 ≤ t) :
    spacePair (heatAverage g t) φ.val = spacePair g (φ.flow t) := by
  rcases ht.eq_or_lt with h|h
  · subst t; simp [spacePair]
  let K (x y : ℝ) := heatKernel t (x-y) * g y * φ x
  have hmk : Measurable (Function.uncurry K) :=
    ((((continuous_heatKernel h).comp (continuous_fst.sub continuous_snd)).measurable.mul
      (hm.comp measurable_snd)).mul (φ.smooth.continuous.measurable.comp measurable_fst))
  have hb := tilt_bound (T := ⟨t,h.le⟩) hm hg h le_rfl
  have hk : Integrable (Function.uncurry K) (volume.prod volume) := by
    apply (integrable_prod_iff hmk.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun x => (hb x).1.mul_const (φ x),?_⟩
    refine (tilt_int φ A κ ⟨t,h.le⟩).mono'
      (hmk.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable ?_
    filter_upwards [] with x
    simp only [Function.uncurry,K, norm_mul _ (φ x),integral_mul_const]
    rw [Real.norm_of_nonneg (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hb x).2 (norm_nonneg _)
  have he := integral_integral_swap hk
  unfold spacePair SmoothTest.flow
  simp_rw [heatAverage_eq_sub _ h]
  refine Eq.trans ?_ (he.trans ?_)
  · simp only [K,integral_mul_const]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  unfold K
  rw [← heatKernel_neg _ (x-y),neg_sub]
  ring

open WeightedConvolution
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {G : SolutionField Ω}

/-- Ordinary Fubini on one sample with exponential growth. The zero-lag
endpoint is discarded only in the time integral. -/
theorem drift_pair (φ : SmoothTest) (hp : PredictableField F G) (ω : Ω)
    (hg : ∀ q ≤ T, ∀ x, ‖G q ω x‖ ≤ A * exp (κ.val*|x|)) :
    spacePair (pointDrift G 0 T ω) φ.val =
      ∫ q in Ioc (0:ℝ) T, Backward.drift φ T G ω q := by
  let I := Ioo 0 (T:ℝ)
  let L (q x : ℝ) := heatAverage (G q.toNNReal ω) (T-q) x * φ x
  have hm : Measurable (Function.uncurry L) := by
    have h : Measurable (fun z : (ℝ × ℝ) × ℝ =>
        heatKernel 1 z.2 * G z.1.1.toNNReal ω (z.1.2 - √(T-z.1.1) * z.2)) := by
      refine ((continuous_heatKernel zero_lt_one).measurable.comp measurable_snd).mul
        ((measurable_field hp).comp (f := fun z : (ℝ × ℝ) × ℝ =>
          (z.1.1.toNNReal,ω,z.1.2 - √(T-z.1.1) * z.2)) ?_)
      fun_prop
    exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.mul
      (φ.smooth.continuous.measurable.comp measurable_snd)
  have mg (q : ℝ≥0) : Measurable (G q ω) :=
    (measurable_field hp).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hi : Integrable (Function.uncurry L) ((volume.restrict I).prod volume) := by
    have hI : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict I) :=
      integrableOn_const (measure_ne_top_of_subset Ioo_subset_Ioc_self measure_Ioc_lt_top.ne)
    apply (hI.mul_prod (tilt_int φ A κ T)).mono' hm.aestronglyMeasurable
    have ht : ∀ᵐ p ∂((volume.restrict I).prod (volume : Measure ℝ)), p.1 ∈ I :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [ht] with p hq
    have h := tilt_bound (T := T) (mg p.1.toNNReal)
      (hg _ (Real.toNNReal_le_iff_le_coe.mpr hq.2.le)) (sub_pos.mpr hq.2)
      (sub_le_self _ hq.1.le) p.2
    simp only [Function.uncurry,L,norm_mul,one_mul,heatAverage_eq_sub _ (sub_pos.mpr hq.2)]
    exact mul_le_mul_of_nonneg_right ((norm_integral_le_integral_norm _).trans h.2) (norm_nonneg _)
  rw [integral_Ioc_eq_integral_Ioo]
  refine Eq.trans ?_ ((integral_integral_swap hi).symm.trans ?_)
  · simp only [spacePair,pointDrift,NNReal.coe_zero,integral_Ioc_eq_integral_Ioo,L,
      integral_mul_const,I]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
  exact heat_pair φ (mg _) (hg _ (Real.toNNReal_le_iff_le_coe.mpr hq.2.le)) (sub_nonneg.mpr hq.2.le)

end SheTheorem.Backward
