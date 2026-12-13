module
public import SheTheorem.HilbertFubini
public import SheTheorem.WeightedHeatOperator
public import SheTheorem.IntegralUpTo

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace SheTheorem.WeightedConvolution
open HilbertIntegral

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : ℝ}

abbrev noiseMeasure (P : Measure Ω) := (volume : Measure ℝ).prod (P.prod (volume : Measure ℝ))
abbrev Scalar (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) :=
  (elementarySubspace P F).topologicalClosure
abbrev Kernel (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) (a : ℝ) :=
  domain (Scalar P F) (Space a)

/-- The Hilbert-valued Walsh isometry in the weighted spatial space. -/
def walsh (W : WhiteNoise P F) (a : ℝ) :
    Kernel P F a →ₗᵢ[ℝ] Lp (Space a) 2 P :=
  HilbertIntegral.integral (Scalar P F) (closureIntegral W) (Space a)

theorem walsh_commutes (W : WhiteNoise P F) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (A : Space a →L[ℝ] E) (K : Kernel P F a) :
    A.compLpL 2 P (walsh W a K) =
      HilbertIntegral.integral (Scalar P F) (closureIntegral W) E (transform (Scalar P F) A K) :=
  commutes _ _ _ _

def slices (G : ℝ → SolutionField Ω) (z : ℝ × Ω × ℝ) (x : ℝ) := zeroExtendField (G x) z

/-- A convenient section form of the square-integrability hypothesis in Lemma 2.15.
Use G x = timeWindow s r (K x) for the half-open interval (s,r]. -/
def finiteKernel (P : Measure Ω) (a : ℝ) (G : ℝ → SolutionField Ω) :=
  (∫⁻ x, ∫⁻ z, ENNReal.ofReal (slices G z x ^ 2) ∂noiseMeasure P ∂spatialMeasure a) ≠ ∞

theorem kernel_exists {G : ℝ → SolutionField Ω} (hg : ∀ x, PredictableField F (G x))
    (hm : Measurable (Function.uncurry (slices G))) (hi : finiteKernel P a G) :
    ∃ K : Kernel P F a, Rows (slices G) K.val := by
  let : CompleteSpace (Scalar P F) :=
    (elementarySubspace P F).isClosed_topologicalClosure.isComplete.completeSpace_coe
  have he := lintegral_lintegral_swap (μ := noiseMeasure P) (ν := spatialMeasure a)
    (f := fun z x => ENNReal.ofReal (slices G z x ^ 2)) (hm.pow_const 2).ennreal_ofReal.aemeasurable
  obtain ⟨X,hx⟩ := exists_rows hm (he.trans_ne hi)
  have hd : ∀ᵐ x ∂spatialMeasure a, MemLp (zeroExtendField (G x)) 2 (noiseMeasure P) := by
    have hw := (memLp_two_iff_integrable_sq hx.square.aestronglyMeasurable).mp hx.square
    filter_upwards [hw.prod_left_ae] with x hxi
    exact (memLp_two_iff_integrable_sq (hg x).measurable_zeroExtend.aestronglyMeasurable).mpr hxi
  refine ⟨⟨X,hx.mem (Scalar P F) ?_⟩,hx⟩
  filter_upwards [hd] with x hx'
  exact ⟨⟨hx'.toLp _,(hg x).mem_closure hx'⟩,hx'.coeFn_toLp⟩

variable {s r : ℝ≥0} {B : SolutionField Ω} {W : WhiteNoise P F} {h : PredictableField F B}

def heatRows (B : SolutionField Ω) (s r : ℝ≥0) := slices (heatIntegrand B s r)

omit m in
theorem heatRows_eq (B : SolutionField Ω) (s r : ℝ≥0) (z : ℝ × Ω × ℝ) (x : ℝ) :
    heatRows B s r z x = delayedConvolutionKernel s r x (z.1,z.2.2) * zeroExtendField B z := by
  unfold heatRows slices zeroExtendField
  split
  · next hz => simp only [heatIntegrand,Real.coe_toNNReal _ hz]
  · simp

theorem measurable_heatRows (h : PredictableField F B) (s r : ℝ≥0) :
    Measurable (Function.uncurry (heatRows B s r)) := by
  simp only [Function.uncurry_def,heatRows_eq]
  exact ((measurable_delayed_sites s).comp
    ((measurable_const.prodMk measurable_snd).prodMk
      (measurable_fst.fst.prodMk measurable_fst.snd.snd))).mul
        (h.measurable_zeroExtend.comp measurable_fst)

theorem finite_heatRows (W : WhiteNoise P F) (h : PredictableField F B) (ha : 0 ≤ a)
    (hi : FiniteInput P B s r a) : finiteKernel P a (heatIntegrand B s r) := by
  have hm := measurable_heatRows h s r
  have hfin : integrated P B s r a ≠ ∞ :=
    ne_top_of_le_ne_top (cost_finite hi) (integrated_le h ha s r)
  unfold finiteKernel spatialMeasure
  have hme : Measurable (fun x => ∫⁻ z, ENNReal.ofReal (heatRows B s r z x ^ 2) ∂noiseMeasure P) :=
    (hm.pow_const 2).ennreal_ofReal.lintegral_prod_left'
  change (∫⁻ x, ∫⁻ z, ENNReal.ofReal (heatRows B s r z x ^ 2) ∂noiseMeasure P
    ∂volume.withDensity (fun x => ENNReal.ofReal (stabilityWeight a x))) ≠ ∞
  rw [lintegral_withDensity_eq_lintegral_mul _
    (continuous_stabilityWeight a).measurable.ennreal_ofReal hme]
  refine Eq.trans_ne ?_ hfin
  symm
  apply lintegral_congr_ae
  filter_upwards [ae_domain h ha hi] with x hx
  let hf := (heatDomain_iff_memLp h).mp hx
  have hn : ‖stochasticConvolution W h hx‖^2 =
      ∫ z, heatRows B s r z x ^ 2 ∂noiseMeasure P := by
    rw [stochasticConvolution,norm_predictableIntegral,← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with z hz
    simp only [heatRows,slices,Real.inner_apply,sq]
    rw [hz]
  rw [Pi.mul_apply]
  congr 1
  unfold energy
  rw [← ofReal_integral_eq_lintegral_ofReal
    (show Integrable (heatEnergyDensity B s r x) (volume.prod P) from hx)
      (Eventually.of_forall fun _ => sq_nonneg _),
    ← norm_sq_stochasticConvolution W h hx,hn]
  exact ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf)
      (Eventually.of_forall fun _ => sq_nonneg _)

/-- The input kernel for the stochastic convolution. The choice of spatial
representatives is immaterial by Lp.ext in both variables. -/
def heatInput (W : WhiteNoise P F) (h : PredictableField F B) (ha : 0 ≤ a)
    (hi : FiniteInput P B s r a) : Kernel P F a :=
  (kernel_exists (h.heatIntegrand s r) (measurable_heatRows h s r)
    (finite_heatRows W h ha hi)).choose

theorem heatInput_rows (W : WhiteNoise P F) (h : PredictableField F B) (ha : 0 ≤ a)
    (hi : FiniteInput P B s r a) : Rows (heatRows B s r) (heatInput W h ha hi).val :=
  (kernel_exists (h.heatIntegrand s r) (measurable_heatRows h s r)
    (finite_heatRows W h ha hi)).choose_spec

def convolution (W : WhiteNoise P F) (h : PredictableField F B) (ha : 0 ≤ a)
    (hi : FiniteInput P B s r a) : Lp (Space a) 2 P :=
  walsh W a (heatInput W h ha hi)

/-- The Hilbert integral agrees with every jointly measurable version of the
scalar Walsh convolution at the given fixed time. -/
theorem IsVersion.convolution_rows {X : (ℝ≥0 × ℝ) → Ω → ℝ}
    (hv : IsVersion W h s X) (ha : 0 ≤ a) (hi : FiniteInput P B s r a) :
    Rows (fun ω x => X (r,x) ω) (convolution W h ha hi) := by
  let : CompleteSpace (Scalar P F) :=
    (elementarySubspace P F).isClosed_topologicalClosure.isComplete.completeSpace_coe
  have hfin : integrated P B s r a ≠ ∞ :=
    ne_top_of_le_ne_top (cost_finite hi) (integrated_le h ha s r)
  obtain ⟨Y,hy⟩ := exists_rows (f := fun ω x => X (r,x) ω) (hv.output_measurable r)
    ((hv.output_eq ha hi).trans_ne hfin)
  have hd : ∀ᵐ x ∂spatialMeasure a, HeatDomain P B s r x :=
    (withDensity_absolutelyContinuous volume _).ae_le (ae_domain h ha hi)
  have he : ∀ᵐ x ∂spatialMeasure a, ∃ k : Scalar P F,
      (k.val : ℝ × Ω × ℝ → ℝ) =ᵐ[noiseMeasure P] (fun z => heatRows B s r z x) ∧
      (closureIntegral W k : Ω → ℝ) =ᵐ[P] (fun ω => X (r,x) ω) := by
    filter_upwards [hd] with x hx
    let hf := (heatDomain_iff_memLp h).mp hx
    exact ⟨⟨hf.toLp _,(h.heatIntegrand s r x).mem_closure hf⟩,hf.coeFn_toLp,
      (hv.agrees r x hx).symm⟩
  obtain ⟨_,hY⟩ := of_sections (Scalar P F) (closureIntegral W)
    (heatInput_rows W h ha hi) hy he
  have heq : convolution W h ha hi = Y := hY
  rwa [heq]

end SheTheorem.WeightedConvolution
