module
public import SheTheorem.BackwardIdentity

@[expose] public section
open Topology Filter MeasureTheory Set Real
open scoped NNReal InnerProductSpace
noncomputable section
namespace SheTheorem.WeightedConvolution
open HilbertIntegral
variable {a : ℝ}

/-- The functional for Lebesgue pairing in the ρ-weighted Hilbert space. -/
theorem test_mem (a : ℝ) (φ : SmoothTest) :
    MemLp (fun x => φ x / stabilityWeight a x) 2 (spatialMeasure a) := by
  have h : Continuous (fun x => φ x / stabilityWeight a x) := φ.smooth.continuous.div (continuous_stabilityWeight a)
    (fun x => (stabilityWeight_pos a x).ne')
  have hk : HasCompactSupport (fun x => φ x / stabilityWeight a x) := by
    simp only [div_eq_mul_inv]
    exact φ.compact.mul_right
  rw [memLp_two_iff_integrable_sq h.aestronglyMeasurable,spatial_integrable_iff]
  simp only [sq]
  exact ((continuous_stabilityWeight a).mul (h.mul h)).integrable_of_hasCompactSupport
    ((hk.mul_right (f' := fun x => φ x / stabilityWeight a x)).mul_left (f := stabilityWeight a))

def testVector (a : ℝ) (φ : SmoothTest) := (test_mem a φ).toLp _

theorem test_inner (φ : SmoothTest) (v : Space a) {f : ℝ → ℝ}
    (h : (v : ℝ → ℝ) =ᵐ[spatialMeasure a] f) :
    ⟪testVector a φ,v⟫_ℝ = spacePair f φ.val := by
  rw [L2.inner_def,spatial_integral]
  apply integral_congr_ae
  filter_upwards [(volume_ac a).ae_eq h,(volume_ac a).ae_eq (test_mem a φ).coeFn_toLp]
    with x hx hy
  unfold testVector
  rw [Real.inner_apply,hx,hy]
  field_simp [(stabilityWeight_pos a x).ne']

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {B : SolutionField Ω}

private theorem project_walsh (W : WhiteNoise P F) (K : Kernel P F a)
    (v : Space a) (g : Scalar P F)
    (h : ∀ᵐ z ∂noiseMeasure P, ⟪v,K.val z⟫_ℝ = g.val z) :
    ∀ᵐ ω ∂P, ⟪v,walsh W a K ω⟫_ℝ = closureIntegral W g ω := by
  let : CompleteSpace (Scalar P F) :=
    (elementarySubspace P F).isClosed_topologicalClosure.isComplete.completeSpace_coe
  have hK : (innerSL ℝ v).compLp K.val = g.val := by
    apply Lp.ext
    filter_upwards [(innerSL ℝ v).coeFn_compLp K.val,h] with z hz he
    rw [hz,innerSL_apply_apply,he]
  have he : (innerSL ℝ v).compLp (walsh W a K) = closureIntegral W g := by
    apply ext_inner_left ℝ
    intro z
    rw [← inner_pure_left,walsh,adjoint_test,inner_pure_left,hK]
    exact (closureIntegral W).toContinuousLinearMap.adjoint_inner_left g z
  filter_upwards [(innerSL ℝ v).coeFn_compLp (walsh W a K)] with ω hω
  rw [he] at hω
  exact hω.symm

omit m in
private theorem pair_row (φ : SmoothTest) (B : SolutionField Ω) (T : ℝ≥0)
    (z : ℝ × Ω × ℝ) (hz : z.1 ≠ T) :
    spacePair (heatRows B 0 T z) φ.val =
      zeroExtendField (timeWindow 0 T (Backward.source φ T B)) z := by
  by_cases h : 0 < z.1 ∧ z.1 < T
  · have hq : z.1.toNNReal ∈ Ioc 0 T :=
      ⟨Real.toNNReal_pos.mpr h.1,Real.toNNReal_le_iff_le_coe.mpr h.2.le⟩
    simp only [spacePair,heatRows_eq,delayedConvolutionKernel,convolutionKernel,NNReal.coe_zero,
      ite_eq_left h.1,ite_eq_left h,zeroExtendField,ite_eq_left h.1.le,timeWindow,
      ite_eq_left hq,Backward.source,Real.coe_toNNReal _ h.1.le,SmoothTest.flow,
      heatAverage_eq_sub _ (sub_pos.mpr h.2),← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [← heatKernel_neg _ (x-z.2.2),neg_sub]
    ring
  have hn : z.1.toNNReal ∉ Ioc 0 T := fun hq =>
    h ⟨Real.toNNReal_pos.mp hq.1,(Real.toNNReal_le_iff_le_coe.mp hq.2).lt_of_ne hz⟩
  simp [spacePair,heatRows_eq,delayedConvolutionKernel,convolutionKernel,h,zeroExtendField,
    timeWindow,hn]

/-- Stochastic Fubini at a fixed terminal time. The endpoint at T is
removed only for the time-Lebesgue integral, never for the stop event. -/
theorem convolution_test (W : WhiteNoise P F) (hp : PredictableField F B)
    (ha : 0 ≤ a) (h : FiniteInput P B 0 T a) (φ : SmoothTest)
    (hi : MemLp (zeroExtendField (Backward.source φ T B)) 2 (noiseMeasure P)) :
    ∀ᵐ ω ∂P, ⟪testVector a φ,convolution W hp ha h ω⟫_ℝ =
      integralUpTo W (Backward.predictable hp φ T) hi T ω := by
  have hI := timeWindow_memLp hi 0 T
  let g : Scalar P F :=
    ⟨hI.toLp _,((Backward.predictable hp φ T).timeWindow 0 T).mem_closure hI⟩
  apply project_walsh W (heatInput W hp ha h) _ g
  have ht : ∀ᵐ t : ℝ ∂volume, t ≠ T := by
    rw [ae_iff]
    simp
  filter_upwards [(heatInput_rows W hp ha h).agrees,hI.coeFn_toLp,
    Measure.quasiMeasurePreserving_fst.ae ht] with z hz hi' ht'
  exact (test_inner φ _ hz).trans ((pair_row φ B T z ht').trans hi'.symm)

end SheTheorem.WeightedConvolution
