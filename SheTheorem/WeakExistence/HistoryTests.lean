module
public import SheTheorem.WeakExistence.SourceTests
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw
open Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {Y : Ω → FieldPath}


open scoped BoundedContinuousFunction
variable {X : Ω → State} {Z : Ω → ℝ}

/- Bounded continuous past tests detect the zero signed integral on the
entire completed past, by closed-set approximation and the π-λ theorem. -/
omit [IsProbabilityMeasure P] in
theorem past_zero (hx : Measurable X) (hz : Integrable Z P)
    (ht : ∀ g : State →ᵇ ℝ, (∫ ω, g (X ω) * Z ω ∂P) = 0)
    {A : Set Ω} (ha : MeasurableSet[aug P (MeasurableSpace.comap X inferInstance)] A) :
    (∫ ω in A, Z ω ∂P) = 0 := by
  obtain ⟨_,⟨S,hs,rfl⟩,he⟩ := ha
  rw [setIntegral_congr_set he]
  have h0 : (∫ ω, Z ω ∂P) = 0 := by
    simpa only [show ∀ x, (1 : State →ᵇ ℝ) x = 1 from fun _ => rfl,one_mul] using ht 1
  clear he
  have gen := (BorelSpace.measurable_eq (α:=State)).trans borel_eq_generateFrom_isClosed
  induction S, hs using MeasurableSpace.induction_on_inter gen isPiSystem_isClosed with
  | empty => simp
  | basic S h =>
    change IsClosed S at h
    let g : ℕ → State →ᵇ ℝ := fun n =>
      ⟨⟨fun x => (h.apprSeq n x).toReal,
        Continuous.comp' NNReal.continuous_coe (h.apprSeq n).continuous⟩,(h.apprSeq n).map_bounded'⟩
    rw [← integral_indicator (hx h.measurableSet)]
    apply tendsto_nhds_unique (f:=fun n => ∫ ω, g n (X ω) * Z ω ∂P) (l:=atTop)
    · apply tendsto_integral_of_dominated_convergence (fun ω => ‖Z ω‖)
      · exact fun n => ((g n).continuous.measurable.comp hx).aestronglyMeasurable.mul
          hz.aestronglyMeasurable
      · exact hz.norm
      · intro n
        filter_upwards [] with ω
        rw [norm_mul]
        apply mul_le_of_le_one_left (norm_nonneg _)
        change ‖((h.apprSeq n (X ω)):ℝ)‖ ≤ 1
        rw [Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg _)]
        exact HasOuterApproxClosed.apprSeq_apply_le_one h n _
      · filter_upwards [] with ω
        have lim := ((NNReal.continuous_coe.tendsto _).comp
          (tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq h) (X ω))).mul
          (tendsto_const_nhds (x:=Z ω))
        change Tendsto (fun n => ((h.apprSeq n (X ω)):ℝ) * Z ω) atTop _
        by_cases hω : X ω ∈ S <;> simpa [Function.comp_def,hω] using lim
    · simpa only [ht] using (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ)))
  | compl S hs ih => rw [preimage_compl,setIntegral_compl (hx hs) hz,h0,ih,sub_zero]
  | iUnion f hd hf ih =>
    rw [preimage_iUnion,integral_iUnion (fun n => hx (hf n))
      (fun _ _ hij => (hd hij).preimage X) hz.integrableOn]
    simp [ih]

omit [IsProbabilityMeasure P] in
theorem multiply_zero {a : MeasurableSpace Ω} (ha : a ≤ m) [IsFiniteMeasure P]
    (hz : Integrable Z P) (he : ∀ A, MeasurableSet[a] A → (∫ ω in A, Z ω ∂P) = 0)
    {η : Ω → ℝ} (hη : Measurable[a] η) (hi : Integrable (η * Z) P) :
    (∫ ω, η ω * Z ω ∂P) = 0 := by
  have hc : (0 : Ω → ℝ) =ᵐ[P] P[Z | a] :=
    ae_eq_condExp_of_forall_setIntegral_eq ha hz (fun _ _ _ => integrable_zero _ _ _)
      (fun A hA _ => by simp [he A hA]) aestronglyMeasurable_zero
  change (∫ ω, (η * Z) ω ∂P) = _
  rw [← integral_condExp ha]
  have h := condExp_mul_of_stronglyMeasurable_left hη.stronglyMeasurable hi hz
  rw [integral_congr_ae (h.trans (EventuallyEq.rfl.mul hc.symm))]
  simp

end SheTheorem.JointLaw
