module

public import SheTheorem.WeightedIsometry

@[expose] public section
open MeasureTheory Set Filter Real
open scoped ENNReal
noncomputable section
namespace SheTheorem.WeightedConvolution
variable {a t : ℝ} {f : ℝ → ℝ}

theorem spatial_integrable_iff :
    Integrable f (spatialMeasure a) ↔ Integrable (fun x => stabilityWeight a x * f x) := by
  rw [spatialMeasure,integrable_withDensity_iff_integrable_smul₀'
    (continuous_stabilityWeight a).measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (stabilityWeight_pos _ _).le,smul_eq_mul]

theorem spatial_integral (a : ℝ) (g : ℝ → ℝ) :
    (∫ x, g x ∂spatialMeasure a) = ∫ x, stabilityWeight a x * g x := by
  rw [spatialMeasure,integral_withDensity_eq_integral_toReal_smul
    (continuous_stabilityWeight a).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (stabilityWeight_pos _ _).le,smul_eq_mul]

private theorem jensen (ht : 0 < t) (x : ℝ) (hm : Measurable f)
    (hi : Integrable (fun y => heatKernel t (x-y) * f y ^ 2)) :
    Integrable (fun y => heatKernel t (x-y) * f y) ∧
    (heatAverage f t x)^2 ≤ ∫ y, heatKernel t (x-y) * f y^2 := by
  let p := fun y => heatKernel t (x-y)
  have hp : Integrable p := integrable_heatKernel_sub ht x
  have hf : Integrable (fun y => p y * f y) := by
    refine (hp.add hi).mono' (hp.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
    filter_upwards [] with y
    rw [Pi.add_apply, Real.norm_eq_abs,abs_mul,abs_of_nonneg (heatKernel_nonneg _ _)]
    change p y * |f y| ≤ p y + p y * f y ^ 2
    have hsmall : |f y| ≤ 1 + f y^2 := by nlinarith [sq_nonneg (|f y| - 1),sq_abs (f y)]
    simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left hsmall (show 0 ≤ p y from heatKernel_nonneg _ _)
  refine ⟨hf,?_⟩
  let c := ∫ y, p y * f y
  have hle := integral_mono ((hf.const_mul (2*c)).sub (hp.const_mul (c^2))) hi
    (fun y => by
      change 2*c*(p y * f y) - c^2*p y ≤ p y * f y^2
      nlinarith only [mul_nonneg (show 0 ≤ p y from heatKernel_nonneg _ _) (sq_nonneg (f y-c))])
  simp only [Pi.sub_apply] at hle
  rw [integral_sub (hf.const_mul _) (hp.const_mul _),integral_const_mul,
    integral_const_mul,show (∫ y, p y) = 1 from integral_heatKernel_sub ht x] at hle
  rw [heatAverage_eq_sub _ ht]
  change c^2 ≤ _
  change 2*c*c - c^2*1 ≤ _ at hle
  linarith

/-- Lemma 2.5 for an arbitrary measurable representative in weighted L². -/
theorem heatAverage_L2_pos (ha : 0 ≤ a) (ht : 0 < t) (hm : Measurable f)
    (hf : MemLp f 2 (spatialMeasure a)) :
    (∀ᵐ x ∂spatialMeasure a, Integrable (fun y => heatKernel t (x-y) * f y)) ∧
    MemLp (heatAverage f t) 2 (spatialMeasure a) ∧
    (∫ x, heatAverage f t x ^ 2 ∂spatialMeasure a) ≤
      exp (a^2*t/2) * ∫ y, f y ^ 2 ∂spatialMeasure a := by
  let g (p : ℝ × ℝ) := heatKernel t (p.1-p.2) * f p.2 ^ 2
  have hk : Measurable (fun p : ℝ × ℝ => heatKernel t (p.1-p.2)) :=
    (continuous_heatKernel ht).measurable.comp (measurable_fst.sub measurable_snd)
  have hg : Measurable g := hk.mul ((hm.comp measurable_snd).pow_const 2)
  have hn (p : ℝ × ℝ) : 0 ≤ g p := mul_nonneg (heatKernel_nonneg _ _) (sq_nonneg _)
  have h₂ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hmaj := (spatial_integrable_iff.mp h₂).const_mul (exp (a^2*t/2))
  have hle (y : ℝ) : (∫ x, g (x,y) ∂spatialMeasure a) ≤
      exp (a^2*t/2) * (stabilityWeight a y * f y^2) := by
    rw [spatial_integral]
    simp only [g,← mul_assoc,integral_mul_const]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [show ∀ x : ℝ, heatKernel t (y-x) = heatKernel t (x-y) from
      fun x => by rw [← heatKernel_neg t (x-y),neg_sub],mul_comm (stabilityWeight a _)] using
      integral_heatKernel_stabilityWeight_le ha ht y
  have hi : Integrable g ((spatialMeasure a).prod volume) := by
    apply (integrable_prod_iff' hg.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [] with y
      rw [spatial_integrable_iff]
      have h₁ := (integrable_heatKernel_sub ht y).bdd_mul
        (continuous_stabilityWeight a).aestronglyMeasurable (Eventually.of_forall (norm_stabilityWeight_le ha))
      refine (h₁.mul_const (f y ^ 2)).congr (Eventually.of_forall fun x => ?_)
      simp only [g,show y-x = -(x-y) by ring,heatKernel_neg,mul_assoc]
    · simp only [Real.norm_of_nonneg (hn _)]
      refine hmaj.mono' hg.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
      filter_upwards [] with y
      rw [Real.norm_of_nonneg (integral_nonneg fun x => hn (x,y))]
      exact hle y
  refine ⟨hi.prod_right_ae.mono fun x hx => (jensen ht x hm hx).1,?_⟩
  have hc : Measurable (heatAverage f t) := by
    rw [show heatAverage f t = fun x => ∫ y, heatKernel t (x-y) * f y from
      funext (heatAverage_eq_sub f ht)]
    exact (hk.mul (hm.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hb : ∀ᵐ x ∂spatialMeasure a, heatAverage f t x ^ 2 ≤ ∫ y, g (x,y) :=
    hi.prod_right_ae.mono fun x hx => (jensen ht x hm hx).2
  have hout : Integrable (fun x => heatAverage f t x ^ 2) (spatialMeasure a) := by
    apply hi.integral_prod_left.mono' (hc.pow_const 2).aestronglyMeasurable
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hb
  refine ⟨(memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr hout,
    (integral_mono_ae hout hi.integral_prod_left hb).trans ?_⟩
  rw [← integral_prod _ hi,integral_prod_symm _ hi,spatial_integral a (fun y => f y^2),
    ← integral_const_mul]
  exact integral_mono hi.integral_prod_right hmaj hle

/-- Lemma 2.5 for an arbitrary measurable representative in weighted L². -/
theorem heatAverage_L2 (ha : 0 ≤ a) (ht : 0 ≤ t) (hm : Measurable f)
    (hf : MemLp f 2 (spatialMeasure a)) :
    MemLp (heatAverage f t) 2 (spatialMeasure a) ∧
    (∫ x, heatAverage f t x ^ 2 ∂spatialMeasure a) ≤
      exp (a^2*t/2) * ∫ y, f y ^ 2 ∂spatialMeasure a := by
  rcases ht.eq_or_lt with he|ht
  · subst t
    simpa [show heatAverage f 0 = f from funext (heatAverage_zero f)] using hf
  exact (heatAverage_L2_pos ha ht hm hf).2

end SheTheorem.WeightedConvolution
