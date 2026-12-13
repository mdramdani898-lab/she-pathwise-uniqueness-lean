module

public import SheTheorem.StabilitySemigroup
public import SheTheorem.ConvolutionMoments

@[expose] public section
open MeasureTheory Set Filter Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem
namespace WeightedConvolution

variable {a t : ℝ}

/-- The singular multiplier in (7) and its exponentially tilted version in (8). -/
def lag (a t : ℝ) := exp (a^2*t/4) / (2 * √(π*t))

theorem lag_nonneg (a t : ℝ) : 0 ≤ lag a t := by unfold lag; positivity

theorem kernel_sq_integrable (ha : 0 ≤ a) (ht : 0 < t) (y : ℝ) :
    Integrable (fun x => stabilityWeight a x * heatKernel t (x-y)^2) := by
  have hi := (integrable_heatKernel_sub (half_pos ht) y).const_mul ((2*√(π*t))⁻¹)
  refine (hi.bdd_mul (continuous_stabilityWeight a).aestronglyMeasurable
    (Eventually.of_forall (norm_stabilityWeight_le ha))).congr (Eventually.of_forall fun x => ?_)
  simp only [heatKernel_sq_half ht,show x-y = -(y-x) by ring,heatKernel_neg]

/-- Equation (26), with c = a²/2. -/
theorem kernel_sq_le (ha : 0 ≤ a) (ht : 0 < t) (y : ℝ) :
    (∫ x, stabilityWeight a x * heatKernel t (x-y)^2) ≤ lag a t * stabilityWeight a y := by
  rw [integral_stabilityWeight_heatKernel_sq ht,lag,div_mul_eq_mul_div,
    show a^2*t/4 = a^2*(t/2)/2 by ring]
  exact div_le_div_of_nonneg_right
    (integral_heatKernel_stabilityWeight_le ha (half_pos ht) y) (by positivity)

theorem kernel_sq_lintegral_le (ha : 0 ≤ a) (ht : 0 < t) (y : ℝ) :
    (∫⁻ x, ENNReal.ofReal (stabilityWeight a x * heatKernel t (x-y)^2)) ≤
      ENNReal.ofReal (lag a t) * ENNReal.ofReal (stabilityWeight a y) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (kernel_sq_integrable ha ht y)
    (Eventually.of_forall fun x => mul_nonneg (stabilityWeight_pos _ _).le (sq_nonneg _)),
    ← ENNReal.ofReal_mul (lag_nonneg _ _)]
  exact ENNReal.ofReal_le_ofReal (kernel_sq_le ha ht y)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {B : SolutionField Ω} {s r : ℝ≥0}

/-- E‖B_q‖² in the weighted spatial space. Extended values avoid any
convention about the Bochner integral of a nonintegrable function. -/
def moment (P : Measure Ω) (B : SolutionField Ω) (a : ℝ) (q : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ y, ENNReal.ofReal (stabilityWeight a y) *
    ENNReal.ofReal (B q.toNNReal ω y ^ 2) ∂volume ∂P

def cost (P : Measure Ω) (B : SolutionField Ω) (s r : ℝ≥0) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ q in Ioo (s:ℝ) (r:ℝ), ENNReal.ofReal (lag b (r-q)) * moment P B a q

/-- Hypothesis (7). The weight a is retained, only the exponential tilt vanishes. -/
def FiniteInput (P : Measure Ω) (B : SolutionField Ω) (s r : ℝ≥0) (a : ℝ) :=
  cost P B s r a 0 ≠ ∞

theorem cost_le (P : Measure Ω) (B : SolutionField Ω) (s r : ℝ≥0) (a : ℝ) :
    cost P B s r a a ≤ ENNReal.ofReal (exp (a^2*(r-s)/4)) * cost P B s r a 0 := by
  unfold cost
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
  rw [← mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  simp only [lag,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_div,exp_zero,
    ← mul_div_assoc,mul_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hq.1.le _) (sq_nonneg _)) (by norm_num))

omit [IsProbabilityMeasure P] in
theorem cost_finite (hi : FiniteInput P B s r a) : cost P B s r a a ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi) (cost_le P B s r a)

/-- Pointwise input energy before choosing versions of the integral. -/
def energy (P : Measure Ω) (B : SolutionField Ω) (s r : ℝ≥0) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (heatEnergyDensity B s r x z) ∂volume.prod P

def integrated (P : Measure Ω) (B : SolutionField Ω) (s r : ℝ≥0) (a : ℝ) :=
  ∫⁻ x, ENNReal.ofReal (stabilityWeight a x) * energy P B s r x

theorem measurable_B (h : PredictableField F B) :
    Measurable (fun z : (ℝ × ℝ) × Ω => B z.1.1.toNNReal z.2 z.1.2) :=
  h.comp ((((measurable_real_toNNReal.comp measurable_fst.fst).prodMk
    measurable_snd).mono le_rfl (predictable_le_ambient F)).prodMk measurable_fst.snd)

theorem measurable_density (h : PredictableField F B) (s : ℝ≥0) :
    Measurable (fun z : (ℝ≥0 × ℝ) × ((ℝ × ℝ) × Ω) =>
      heatEnergyDensity B s z.1.1 z.1.2 z.2) := by
  have hb : Measurable (fun z : (ℝ≥0 × ℝ) × ((ℝ × ℝ) × Ω) => B z.2.1.1.toNNReal z.2.2 z.2.1.2) :=
    (measurable_B h).comp measurable_snd
  unfold heatEnergyDensity delayedConvolutionKernel convolutionKernel heatKernel
  refine (Measurable.mul ?_ hb).pow_const 2
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd.fst.fst)
    (Measurable.ite ((measurableSet_lt measurable_const measurable_snd.fst.fst).inter
      (measurableSet_lt measurable_snd.fst.fst
        (measurable_coe_nnreal_real.comp measurable_fst.fst))) ?_ measurable_const) measurable_const
  refine Measurable.ite (measurableSet_lt measurable_const
    ((measurable_coe_nnreal_real.comp measurable_fst.fst).sub measurable_snd.fst.fst)) ?_ measurable_const
  fun_prop

theorem measurable_energy (h : PredictableField F B) (s : ℝ≥0) :
    Measurable (fun p : ℝ≥0 × ℝ => energy P B s p.1 p.2) :=
  (measurable_density h s).ennreal_ofReal.lintegral_prod_right'

omit [IsProbabilityMeasure P] in
theorem domain_iff (h : PredictableField F B) (x : ℝ) :
    HeatDomain P B s r x ↔ energy P B s r x ≠ ∞ :=
  (lintegral_ofReal_ne_top_iff_integrable
    (h.measurable_heatEnergyDensity s r x).aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _)).symm


private def joint (B : SolutionField Ω) (s r : ℝ≥0) (a : ℝ) (x : ℝ) (z : (ℝ × ℝ) × Ω) :=
  ENNReal.ofReal (stabilityWeight a x) * ENNReal.ofReal (heatEnergyDensity B s r x z)

private theorem measurable_joint (h : PredictableField F B) (s r : ℝ≥0) (a : ℝ) :
    Measurable (Function.uncurry (joint B s r a)) :=
  (((continuous_stabilityWeight a).measurable.comp measurable_fst).ennreal_ofReal).mul
    (((measurable_density h s).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).ennreal_ofReal)

private theorem swap_energy (h : PredictableField F B) (s r : ℝ≥0) (a : ℝ) :
    integrated P B s r a =
      ∫⁻ q, ∫⁻ y, ∫⁻ ω, ∫⁻ x, joint B s r a x ((q,y),ω) ∂volume ∂P ∂volume ∂volume := by
  have hm := measurable_joint h s r a
  have hn : Measurable (fun z => ∫⁻ x, joint B s r a x z) := hm.lintegral_prod_left
  unfold integrated energy
  simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change (∫⁻ x, ∫⁻ z, joint B s r a x z ∂volume.prod P) = _
  rw [lintegral_lintegral_swap (f := joint B s r a) hm.aemeasurable,
    lintegral_prod _ hn.aemeasurable,Measure.volume_eq_prod ℝ ℝ,
    lintegral_prod _ (hn.lintegral_prod_right' (ν := P)).aemeasurable]

omit m in
private theorem inner_le (ha : 0 ≤ a) (s r : ℝ≥0) (q y : ℝ) (ω : Ω) :
    (∫⁻ x, joint B s r a x ((q,y),ω)) ≤
    (Ioo (s:ℝ) (r:ℝ)).indicator (fun v => ENNReal.ofReal (lag a (r-v)) *
      (ENNReal.ofReal (stabilityWeight a y) * ENNReal.ofReal (B v.toNNReal ω y ^ 2))) q := by
  by_cases hq : q ∈ Ioo (s:ℝ) (r:ℝ)
  · have hp : 0 < q ∧ q < (r:ℝ) := ⟨s.property.trans_lt hq.1,hq.2⟩
    rw [indicator_of_mem hq,← mul_assoc]
    refine le_trans ?_ (mul_le_mul_left (kernel_sq_lintegral_le ha (sub_pos.mpr hq.2) y) _)
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro x
    simp only [joint, heatEnergyDensity,delayedConvolutionKernel,ite_eq_left hq.1,
      convolutionKernel,ite_eq_left hp,mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_mul (stabilityWeight_pos _ _).le,mul_assoc,le_refl]
  · rw [indicator_of_notMem hq]
    have hz (x : ℝ) : delayedConvolutionKernel s r x (q,y) = 0 := by
      by_cases hq' : (s:ℝ) < q
      · have hr : ¬q < (r:ℝ) := fun hr => hq ⟨hq',hr⟩
        simp [delayedConvolutionKernel,convolutionKernel,hr]
      · simp [delayedConvolutionKernel,hq']
    simp [joint,heatEnergyDensity,hz]

theorem integrated_le (h : PredictableField F B) (ha : 0 ≤ a) (s r : ℝ≥0) :
    integrated P B s r a ≤ cost P B s r a a := by
  rw [swap_energy h,cost,← lintegral_indicator measurableSet_Ioo]
  apply lintegral_mono
  intro q
  refine le_trans (lintegral_mono fun y => lintegral_mono (inner_le (B := B) ha s r q y)) ?_
  by_cases hq : q ∈ Ioo (s:ℝ) (r:ℝ)
  · simp only [indicator_of_mem hq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hm : Measurable (fun z : ℝ × Ω => ENNReal.ofReal (stabilityWeight a z.1) *
        ENNReal.ofReal (B q.toNNReal z.2 z.1 ^ 2)) :=
      (((continuous_stabilityWeight a).measurable.comp measurable_fst).ennreal_ofReal).mul
        ((((measurable_B h).comp ((measurable_const.prodMk measurable_fst).prodMk
          measurable_snd)).pow_const 2).ennreal_ofReal)
    unfold moment
    rw [← lintegral_lintegral_swap (f := fun y ω => ENNReal.ofReal (stabilityWeight a y) *
      ENNReal.ofReal (B q.toNNReal ω y ^ 2)) hm.aemeasurable]
    simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, le_refl]
  · simp [indicator_of_notMem hq]

theorem ae_domain (h : PredictableField F B) (ha : 0 ≤ a) (hi : FiniteInput P B s r a) :
    ∀ᵐ x ∂(volume : Measure ℝ), HeatDomain P B s r x := by
  have hm : Measurable (fun x => ∫⁻ z, joint B s r a x z ∂volume.prod P) :=
    (measurable_joint h s r a).lintegral_prod_right
  have hfin : integrated P B s r a ≠ ∞ := ne_top_of_le_ne_top (cost_finite hi)
    (integrated_le (P := P) h ha s r)
  unfold integrated energy at hfin
  simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hfin
  filter_upwards [ae_lt_top (μ := volume) hm hfin] with x hx
  unfold joint at hx
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hx
  rw [domain_iff h]
  exact fun he => hx.ne (ENNReal.mul_eq_top.mpr (.inl
    ⟨(ENNReal.ofReal_pos.mpr (stabilityWeight_pos a x)).ne',he⟩))

end WeightedConvolution
end SheTheorem
