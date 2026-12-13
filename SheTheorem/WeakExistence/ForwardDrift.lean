module
public import SheTheorem.WeakExistence.ForwardNoise

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw.Forward
open Picard WeightedConvolution HilbertIntegral
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {Y : Ω → FieldPath}
    {b σ : Coefficient} {f : CTem} {T r : ℝ≥0} {M : ℝ} {G B : SolutionField Ω}

def row (G : SolutionField Ω) (ω : Ω) (p : Plane) := G p.1.toNNReal ω p.2

def D (G : SolutionField Ω) (ψ : SmoothTest) (r : ℝ≥0) (ω : Ω) :=
  ∫ p : Plane, row G ω p * pulse ψ r p.1 p.2

omit m in
theorem path_growth (h : ConditionH b σ) (Y : Ω → FieldPath) (T : ℝ≥0) (ω : Ω) :
    ∃ C : ℝ, ∀ q ≤ T, ∀ x, ‖applyField b (readPath Y) q ω x‖ ≤ C * exp (1 * |x|) := by
  obtain ⟨_,_,hh⟩ := h
  obtain ⟨K,_,_,_,_,hk⟩ := hh T
  let κ : PositiveExponent := ⟨1,one_pos⟩
  obtain ⟨V,hV⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    (CTem.continuous_iff_weighted.mp (Y ω).continuous κ).continuousOn
  refine ⟨K*(1+V),fun q hq x => ?_⟩
  have ht : |Y ω q x| ≤ V * exp (1 * |x|) := ((Y ω q).exponential_bound κ x).trans
    (mul_le_mul_of_nonneg_right (hV _ ⟨bot_le,hq⟩) (exp_pos _).le)
  rw [Real.norm_eq_abs,mul_assoc,add_mul,one_mul]
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans
    ((hk.growth _ hq x _).trans (mul_le_mul_of_nonneg_left (add_le_add
      (one_le_exp_iff.mpr (by positivity)) ht) K.property))

theorem drift_env (hp : PredictableField F G) (ω : Ω)
    (hg : ∀ q ≤ T, ∀ x, ‖G q ω x‖ ≤ M * exp (1 * |x|)) :
    Envelope volume T Prod.fst Prod.snd (row G ω) := by
  have hm : Measurable (row G ω) := (measurable_field hp).comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd))
  have hw : Measurable (fun z : Plane => weightBox T z.1 z.2) :=
    Measurable.ite (measurable_fst measurableSet_Ioc)
      (measurable_const.mul (continuous_abs.measurable.comp measurable_snd)).exp measurable_const
  refine ⟨measurable_fst,measurable_snd,hm,?_⟩
  rw [Measure.volume_eq_prod ℝ ℝ]
  have ht : Integrable ((Ioc (0:ℝ) T).indicator fun _ => M) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  apply (ht.mul_prod (integrable_exp_neg_abs (by norm_num : (0:ℝ)<1))).mono'
    (hm.norm.mul hw).aestronglyMeasurable
  filter_upwards [] with z
  by_cases hz : z.1 ∈ Ioc (0:ℝ) T
  · simp only [Pi.mul_apply,row,weightBox,hz,ite_true,indicator_of_mem]
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (exp_pos _).le)]
    refine (mul_le_mul_of_nonneg_right (hg _ (Real.toNNReal_le_iff_le_coe.mpr hz.2) _)
      (exp_pos _).le).trans ?_
    rw [mul_assoc,← exp_add,show 1 * |z.2| + -2 * |z.2| = -1 * |z.2| by ring]
  simp only [Pi.mul_apply,weightBox,hz,ite_false,indicator,mul_zero,norm_zero,zero_mul,le_refl]

omit m in
theorem drift_eval {ω : Ω} (he : Envelope volume T Prod.fst Prod.snd (row G ω))
    (hr : r ≤ T) (ψ : SmoothTest) :
    D G ψ r ω = ∫ q in Ioc (0:ℝ) r, Backward.drift ψ r G ω q := by
  have hi := he.at_time ψ (r:=r) ⟨r.property,hr⟩
  rw [Measure.volume_eq_prod ℝ ℝ] at hi
  unfold D
  rw [Measure.volume_eq_prod ℝ ℝ,integral_prod _ hi,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [] with q
  by_cases hq : q ∈ Ioc (0:ℝ) r <;>
    simp only [pulse,hq,ite_true,ite_false,indicator,
      mul_zero,integral_zero,Backward.drift,spacePair,row]

omit m in
theorem drift_formula {ω : Ω} (he : Envelope volume T Prod.fst Prod.snd (row G ω))
    (ψ : SmoothTest) :
    IntegrableOn (fun q : ℝ => D G ψ.dx.dx q.toNNReal ω) (Ioc (0:ℝ) T) ∧
    IntegrableOn (fun q : ℝ => spacePair (G q.toNNReal ω) ψ.val) (Ioc (0:ℝ) T) ∧
    D G ψ T ω - (∫ q in Ioc (0:ℝ) T, spacePair (G q.toNNReal ω) ψ.val) =
      (1/2:ℝ) * ∫ q in Ioc (0:ℝ) T, D G ψ.dx.dx q.toNNReal ω := by
  have hh := he.at_entry ψ
  rw [Measure.volume_eq_prod ℝ ℝ] at hh
  have e (q : ℝ) :
      (∫ x, row G ω (q,x) * entry ψ T q x) =
      (Ioc (0:ℝ) T).indicator (fun q => spacePair (G q.toNNReal ω) ψ.val) q := by
    by_cases hq : q ∈ Ioc (0:ℝ) T <;>
      simp only [entry,hq,ite_true,ite_false,indicator,
        mul_zero,integral_zero,spacePair,row]
  have eq : (fun q => ∫ z : Plane, row G ω z * pulse ψ.dx.dx q z.1 z.2)
      =ᵐ[volume.restrict (Ioc (0:ℝ) T)] (fun q => D G ψ.dx.dx q.toNNReal ω) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    rw [D,Real.coe_toNNReal _ hq.1.le]
  refine ⟨(he.space_time ψ.dx.dx).integral_prod_left.congr eq,
    (integrable_indicator_iff measurableSet_Ioc).mp
      (hh.integral_prod_left.congr (ae_of_all _ e)),?_⟩
  have hf := he.formula ψ
  have he' := (integral_prod _ hh).trans ((integral_congr_ae (ae_of_all _ e)).trans
    (integral_indicator measurableSet_Ioc))
  rw [← Measure.volume_eq_prod ℝ ℝ] at he'
  rw [← he',← integral_congr_ae eq]
  exact hf

end SheTheorem.JointLaw.Forward
