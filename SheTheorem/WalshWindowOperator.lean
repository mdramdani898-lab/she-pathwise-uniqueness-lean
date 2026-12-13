module
public import SheTheorem.MildRestart

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.WeightedConvolution
open HilbertIntegral

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s r : ℝ≥0} {a : ℝ} {G : ℝ → SolutionField Ω}

/-- Predictable in (time,sample), jointly Borel in (output space,input space). -/
def PredictableKernel (F : Filtration ℝ≥0 m) (G : ℝ → SolutionField Ω) : Prop :=
  letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  Measurable (fun p : (ℝ≥0 × Ω) × (ℝ × ℝ) => G p.2.1 p.1.1 p.1.2 p.2.2)

theorem PredictableKernel.section_field (h : PredictableKernel F G) (x : ℝ) :
    PredictableField F (G x) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact h.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

theorem PredictableKernel.window (h : PredictableKernel F G) (s r : ℝ≥0) :
    Measurable (Function.uncurry (slices (fun x => timeWindow s r (G x)))) := by
  have ht : Measurable (fun z : (ℝ × Ω × ℝ) × ℝ => z.1.1.toNNReal) :=
    measurable_real_toNNReal.comp measurable_fst.fst
  have hp := (ht.prodMk measurable_fst.snd.fst).mono le_rfl (predictable_le_ambient F)
  exact Measurable.ite (measurableSet_le measurable_const measurable_fst.fst)
    (Measurable.ite (ht measurableSet_Ioc)
      (h.comp (hp.prodMk (measurable_snd.prodMk measurable_fst.snd.snd))) measurable_const)
    measurable_const

/-- Lemma 2.15 in the actual weighted white-noise space. The energy is taken
on the zero extension of (s,r], with row measure dq dP dy and column measure ρ dx. -/
theorem window_commutes (W : WhiteNoise P F) (h : PredictableKernel F G)
    (hi : (∫⁻ z, ∫⁻ x, ENNReal.ofReal (slices (fun x => timeWindow s r (G x)) z x ^ 2)
      ∂spatialMeasure a ∂noiseMeasure P) ≠ ∞)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (A : Space a →L[ℝ] E) :
    ∃ K : Kernel P F a, Rows (slices (fun x => timeWindow s r (G x))) K.val ∧
      A.compLpL 2 P (walsh W a K) =
        HilbertIntegral.integral (Scalar P F) (closureIntegral W) E (transform (Scalar P F) A K) := by
  have he := lintegral_lintegral_swap (μ := noiseMeasure P) (ν := spatialMeasure a)
    (f := fun z x => ENNReal.ofReal (slices (fun x => timeWindow s r (G x)) z x ^ 2))
    ((h.window s r).pow_const 2).ennreal_ofReal.aemeasurable
  obtain ⟨K,hk⟩ := kernel_exists (fun x => (h.section_field x).timeWindow s r)
    (h.window s r) (a := a) (P := P) (he.symm.trans_ne hi)
  exact ⟨K,hk,walsh_commutes W A K⟩

variable {B : SolutionField Ω}

theorem convolution_same (W : WhiteNoise P F) (h : PredictableField F B) (ha : 0 ≤ a)
    (hi : FiniteInput P B s s a) : convolution W h ha hi = 0 := by
  have eq := convolution_restart W h ha (le_refl s) hi (le_refl s) hi
  rw [← evolve_sub P ha (le_refl s),tsub_self,evolve_zero] at eq
  exact add_left_cancel (eq.symm.trans (add_zero _).symm)

omit [IsProbabilityMeasure P] in
theorem finiteInput_same (P : Measure Ω) (B : SolutionField Ω) (s : ℝ≥0) (a : ℝ) :
    FiniteInput P B s s a := by simp [FiniteInput,cost]

end SheTheorem.WeightedConvolution
