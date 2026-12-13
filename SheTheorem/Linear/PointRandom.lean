module
public import SheTheorem.Linear.PointDual
public import SheTheorem.Linear.PointPulse

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear.Point
open WeightedConvolution HilbertIntegral

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t r q : ℝ≥0} {a δ : ℝ}
    {W : WhiteNoise P F} {ε : ℝ≥0} {u : Lp ℝ 2 P} {v : FieldL2 P}
    (D : Data P F s t a) (Y : Trial P F s t a)

def arrival (s r : ℝ≥0) (p : ℝ × Ω × ℝ) := max (s:ℝ) (min (r:ℝ) p.1)
def site (p : ℝ × Ω × ℝ) := p.2.2

def load (v : FieldL2 P) (r : ℝ≥0) (z : ℝ × Ω × ℝ) :=
  v z * zeroExtendField (timeWindow s r (D.β.mul Y)) z

def weight (ha : 0 < a) : Probe a :=
  ⟨ha,stabilityWeight a,continuous_stabilityWeight a,1,zero_le_one,fun z => by
    rw [Real.norm_of_nonneg (stabilityWeight_pos _ _).le,one_mul]⟩

omit [IsProbabilityMeasure P] in
theorem cut (L : Probe a) (hr : r ∈ Icc s t) (z : ℝ × Ω × ℝ) :
    zeroExtendField (timeWindow 0 r (timeWindow s t (input D Y L))) z =
      L.k (site z) * zeroExtendField (timeWindow s r (D.β.mul Y)) z := by
  by_cases h : z.1.toNNReal ∈ Ioc s r
  · have ht := Ioc_subset_Ioc le_rfl hr.2 h
    have h0 := Ioc_subset_Ioc (show (0:ℝ≥0) ≤ s from bot_le) le_rfl h
    simp only [zeroExtendField,timeWindow,ite_eq_left h,ite_eq_left ht,ite_eq_left h0,input,site]
    split <;> simp
  have hh : ¬(z.1.toNNReal ∈ Ioc 0 r ∧ z.1.toNNReal ∈ Ioc s t) :=
    fun e => h ⟨e.2.1,e.1.2⟩
  by_cases e : z.1.toNNReal ∈ Ioc 0 r
  · simp only [zeroExtendField,timeWindow,ite_eq_left e,ite_eq_right h,ite_eq_right (not_and.mp hh e),ite_self,mul_zero]
  simp only [zeroExtendField,timeWindow,ite_eq_right e,ite_eq_right h,ite_self,mul_zero]

theorem random_source (v : FieldL2 P) (hr : r ∈ Icc s t) :
    Source (noiseMeasure P) a s r (arrival s r) site (load D Y v r) := by
  refine ⟨measurable_const.max (measurable_const.min measurable_fst),measurable_snd.snd,
    (Lp.stronglyMeasurable v).measurable.mul
      (((D.β.predictable Y).timeWindow s r).measurable_zeroExtend),
    Eventually.of_forall fun p => ⟨le_max_left _ _,max_le hr.1 (min_le_left _ _)⟩,?_⟩
  have hh := (Lp.memLp v).integrable_mul
    (timeWindow_memLp (input_mem D Y (weight D.positive)) 0 r)
  refine hh.norm.congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.mul_apply,cut D Y _ hr z,load,weight]
  rw [mul_comm (stabilityWeight _ _),← mul_assoc,norm_mul _ (stabilityWeight _ _),
    Real.norm_of_nonneg (stabilityWeight_pos _ _).le]

theorem random_entry (hv : Dual W ε u v) (L : Probe a) (hr : r ∈ Icc s t) :
    ⟪u,integralUpTo W (kernel_pred D Y L ε) (kernel_mem D Y L ε) r⟫_ℝ =
      entry (noiseMeasure P) site (load D Y v r) L := by
  have he := Smooth.increment W ε ((input_pred D Y L).timeWindow s t)
    (input_mem D Y L) (show (0:ℝ≥0) ≤ r from bot_le)
  rw [integralUpTo_zero,sub_zero] at he
  erw [he,hv,entry,← pair_column v _ (timeWindow_memLp (input_mem D Y L) 0 r).coeFn_toLp]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [cut D Y L hr z,load]
  ring

theorem random_response (hv : Dual W ε u v) (L : Probe a) (hr : r ∈ Icc s t)
    (hq : q ∈ Ioc s r) :
    test u L (Smooth.noise W ε D.β Y D.positive ⟨hq.1.le,hq.2.trans hr.2⟩) =
      response (noiseMeasure P) (arrival s r) site (load D Y v r) L q := by
  rw [hv.project D Y L (show q ∈ Ioc s t from ⟨hq.1,hq.2.trans hr.2⟩),response]
  apply integral_congr_ae
  have hn : ∀ᵐ z : ℝ ∂volume, z ≠ q := by rw [ae_iff]; simp
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hn] with z hz
  have he : z.1.toNNReal ∈ Ioc s r ↔ z.1 ∈ Ioc (s:ℝ) r := by
    simp [Real.lt_toNNReal_iff_coe_lt,Real.toNNReal_le_iff_le_coe]
  by_cases hs : (s:ℝ) < z.1
  · have hp := s.property.trans_lt hs
    by_cases hl : z.1 < q
    · have hu := hl.le.trans (show (q:ℝ) ≤ r from hq.2)
      have hw := he.mpr ⟨hs,hu⟩
      have hk := L.on_kernel (sub_pos.mpr hl) z.2.2
      unfold Probe.test at hk
      simp only [Probe.test,heatRows_eq,delayedConvolutionKernel,convolutionKernel,
        ite_eq_left hs,ite_eq_left (And.intro hp hl),timeWindow,zeroExtendField,
        ite_eq_left hp.le,load,ite_eq_left hw,pulse,arrival,min_eq_right hu,max_eq_right hs.le,
        ite_eq_left hl.le,site,← mul_assoc,integral_mul_const,hk]
      ring
    have hg := (lt_of_not_ge (fun h => hl (lt_of_le_of_ne h hz)))
    by_cases hrz : z.1 ≤ r
    · simp [Probe.test,heatRows_eq,delayedConvolutionKernel,convolutionKernel,hl,pulse,
        arrival,min_eq_right hrz,max_eq_right hs.le,hg.not_ge]
    · simp [Probe.test,heatRows_eq,delayedConvolutionKernel,convolutionKernel,hl,load,
        zeroExtendField,timeWindow,he,hrz]
  · simp [Probe.test,heatRows_eq,delayedConvolutionKernel,hs,load,zeroExtendField,timeWindow,he]
end SheTheorem.Linear.Point
