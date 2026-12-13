module
public import SheTheorem.BackwardFubini
public import SheTheorem.BackwardWalsh

@[expose] public section
open Topology Filter MeasureTheory Set Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.WeightedConvolution
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {B G : SolutionField Ω}
    {a M : ℝ} {κ : PositiveExponent}

/-- Projection of the three terms of the actual Hilbert mild state.
The drift uses a pathwise exponential bound supplied by stopping. -/
theorem original_test (W : WhiteNoise P F) (hg : PredictableField F G)
    (hb : PredictableField F B) (f : CTem) (h : RestartEnvelope P G B T M κ.val)
    (ha : 0 < a) (hk : 2*κ.val < a) (hG : Backward.Growth P G T κ)
    (φ : SmoothTest) (hi : MemLp (zeroExtendField (Backward.source φ T B)) 2 (noiseMeasure P)) :
    ∀ᵐ ω ∂P, ⟪testVector a φ,originalState W hg hb f h ha hk (le_refl T) ω⟫_ℝ =
      spacePair f (φ.flow T) +
        (∫ q in Ioc (0:ℝ) T, Backward.drift φ T G ω q) +
        integralUpTo W (Backward.predictable hb φ T) hi T ω := by
  obtain ⟨A,hA⟩ := hG
  let X := evolve P ha.le T (Lp.const 2 P (initialClass ha f))
  let Y := drift ha.le (h.second.1.state hg ha hk) 0 T
  have hd : Represents Y (pointDrift G 0 T) := (h.second.1.drift_rows hg ha hk 0 le_rfl).2.agrees
  have hI := h.second.2.input hb ha.le hk (show (0:ℝ≥0) ≤ T from bot_le) le_rfl
  let Z := convolution W hb ha.le hI
  filter_upwards [hA,represents_initial P ha f T,hd,convolution_test W hb ha.le hI φ hi,
    Lp.coeFn_add (X+Y) Z,Lp.coeFn_add X Y] with ω hw hx hy hz he he'
  change ⟪testVector a φ,(X+Y+Z) ω⟫_ℝ = _
  erw [he,Pi.add_apply,he',Pi.add_apply,inner_add_right,inner_add_right,
    test_inner φ (X ω) hx,test_inner φ (Y ω) hy,hz,
    Backward.heat_pair φ f.toContinuousMap.continuous.measurable (f.exponential_bound κ) T.property,
    Backward.drift_pair φ hg ω hw]
  rfl

omit [IsProbabilityMeasure P] in
/-- A dense sequence in the range of the weighted test vectors suffices
to place all test equalities at a fixed time on one event. -/
theorem common_test_event (X : State P a) (U : Ω → ℝ → ℝ)
    (hp : ∀ᵐ ω ∂P, ∃ f : CTem, ∀ x, U ω x = f x) (ha : 0 < a)
    (h : ∀ φ, ∀ᵐ ω ∂P, ⟪testVector a φ,X ω⟫_ℝ = spacePair (U ω) φ.val) :
    ∀ᵐ ω ∂P, ∀ φ, ⟪testVector a φ,X ω⟫_ℝ = spacePair (U ω) φ.val := by
  let S := range (testVector a)
  let : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : Nonempty S := ⟨⟨_,Backward.χ,rfl⟩⟩
  let d := TopologicalSpace.denseSeq S
  choose ψ hψ using fun n => (d n).property
  filter_upwards [hp,ae_all_iff.mpr fun n => h (ψ n)] with ω hw hd
  obtain ⟨f,hf⟩ := hw
  have he (φ : SmoothTest) : ⟪testVector a φ,initialClass ha f⟫_ℝ = spacePair (U ω) φ.val :=
    test_inner φ _ ((ctem_mem ha f).coeFn_toLp.trans (Eventually.of_forall fun x => (hf x).symm))
  intro φ
  rw [← he]
  change ⟪(⟨_,φ,rfl⟩ : S).val,X ω⟫_ℝ = _
  refine (TopologicalSpace.denseRange_denseSeq S).induction_on
    (p := fun v => ⟪v.val,X ω⟫_ℝ = ⟪v.val,initialClass ha f⟫_ℝ) ⟨_,φ,rfl⟩
    (isClosed_eq (continuous_subtype_val.inner continuous_const)
      (continuous_subtype_val.inner continuous_const)) ?_
  intro n
  change ⟪(d n).val,X ω⟫_ℝ = ⟪(d n).val,initialClass ha f⟫_ℝ
  rw [← hψ n,hd n,he]

end SheTheorem.WeightedConvolution
