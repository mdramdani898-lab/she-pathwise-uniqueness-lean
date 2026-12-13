module
public import SheTheorem.WeakExistence.ForwardBox

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw.Forward
open Picard WeightedConvolution HilbertIntegral
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {Y : Ω → FieldPath}
    {b σ : Coefficient} {f : CTem} {T r : ℝ≥0} {M : ℝ} {G B : SolutionField Ω}

/-- One adjoint density per event works simultaneously for all integrands. -/
theorem event_dual (W : WhiteNoise P F) {A : Set Ω} (ha : MeasurableSet A) :
    ∃ D : Lp ℝ 2 (noiseMeasure P), ∀ {H : SolutionField Ω} (hp : PredictableField F H)
      (hf : MemLp (zeroExtendField H) 2 (noiseMeasure P)),
      (∫ ω in A, predictableIntegral W hp hf ω ∂P) =
      ∫ z, D z * zeroExtendField H z ∂noiseMeasure P := by
  let : CompleteSpace (Scalar P F) :=
    (elementarySubspace P F).isClosed_topologicalClosure.isComplete.completeSpace_coe
  let y := indicatorConstLp 2 ha (measure_ne_top P A) (1:ℝ)
  let L := (closureIntegral W).toContinuousLinearMap
  let D := L.adjoint y
  refine ⟨D.val,fun {H} hp hf => ?_⟩
  let v : Scalar P F := ⟨hf.toLp _,hp.mem_closure hf⟩
  have he : inner ℝ (predictableIntegral W hp hf) y = inner ℝ (hf.toLp _) D.val :=
    (L.adjoint_inner_right v y).symm
  rw [L2.inner_def,L2.inner_def] at he
  refine Eq.trans ?_ (he.trans ?_)
  · rw [← integral_indicator ha]
    apply integral_congr_ae
    filter_upwards [indicatorConstLp_coeFn (p:=2) (hs:=ha) (hμs:=measure_ne_top P A) (c:=(1:ℝ))] with ω hw
    by_cases hω : ω ∈ A <;> simp [y,hw,hω]
  · apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with z hz
    rw [Real.inner_apply,hz,mul_comm]

theorem dual_envelope (hp : PredictableField F B) (h : SecondBound P B T M 1)
    (D : Lp ℝ 2 (noiseMeasure P)) :
    Envelope (noiseMeasure P) T Prod.fst (fun z => z.2.2) (fun z => D z * coeff B z) := by
  refine ⟨measurable_fst,measurable_snd.snd,(Lp.stronglyMeasurable D).measurable.mul
    (coeff_meas hp),?_⟩
  apply ((Lp.memLp D).integrable_mul (box_mem hp h)).norm.congr
  filter_upwards [] with z
  have hw : 0 ≤ weightBox T z.1 z.2.2 := by unfold weightBox; split <;> positivity
  rw [Pi.mul_apply,box,← mul_assoc,norm_mul,Real.norm_of_nonneg hw]

def instant (ψ : SmoothTest) (B : SolutionField Ω) : SolutionField Ω :=
  fun q ω x => ψ x * B q ω x

omit m in
theorem entry_eq (ψ : SmoothTest) (B : SolutionField Ω) (T : ℝ≥0) (z : Pt Ω) :
    zeroExtendField (timeWindow 0 T (instant ψ B)) z =
      coeff B z * entry ψ T z.1 z.2.2 := by
  have eq : z.1.toNNReal ∈ Ioc 0 T ↔ z.1 ∈ Ioc (0:ℝ) T :=
    and_congr Real.toNNReal_pos Real.toNNReal_le_iff_le_coe
  unfold zeroExtendField instant timeWindow coeff entry
  simp only [eq]
  by_cases hz : z.1 ∈ Ioc (0:ℝ) T
  · simp only [hz,hz.1.le,ite_true,mul_comm]
  simp only [hz,ite_false,ite_self,mul_zero]

theorem source_up (W : WhiteNoise P F) (hp : PredictableField F B)
    (ψ : SmoothTest) (r : ℝ≥0)
    (hf : MemLp (zeroExtendField (Backward.source ψ r B)) 2 (noiseMeasure P)) :
    integralUpTo W (Backward.predictable hp ψ r) hf r =
      predictableIntegral W (Backward.predictable hp ψ r) hf := by
  unfold integralUpTo predictableIntegral
  apply congrArg (closureIntegral W)
  apply Subtype.ext
  apply MemLp.toLp_congr (timeWindow_memLp hf 0 r) hf
  rw [Backward.source,Moments.window_eq]

end SheTheorem.JointLaw.Forward
