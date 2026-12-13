module
public import SheTheorem.ContinuedWeakEquation
public import SheTheorem.StoppedEnvelope

@[expose] public section
open Topology Filter MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {u : SolutionField Ω} {τ : Ω → WithTop ℝ≥0}
    {T : ℝ≥0} {b σ : Coefficient} {n : ℝ} {f : CTem}

/-- Compactly supported tests of the stopped source are globally square
integrable when the stopping time is bounded by the given horizon. -/
theorem stoppedTest_memLp (φ : SmoothTest) (hp : PredictableField F (testedDiffusion σ u φ))
    (hτ : IsStoppingTime F τ) (ht : ∀ᵐ ω ∂P, τ ω ≤ ↑T) (hH : ConditionH b σ)
    (κ : PositiveExponent)
    (hloc : ∀ᵐ ω ∂P, ∀ q ≤ T, (q : WithTop ℝ≥0) ≤ τ ω →
      ∀ y, temWeight κ y * |u q ω y| ≤ n) :
    MemLp (zeroExtendField (stopField τ (testedDiffusion σ u φ))) 2
      (volume.prod (P.prod volume)) := by
  obtain ⟨_,_,hc⟩ := hH
  obtain ⟨C,_,_,_,_,hb⟩ := hc T
  let E (x : ℝ) := exp (κ.val * |x|)
  let D (x : ℝ) := (C:ℝ) * (1+n*E x)
  let g (x : ℝ) := φ x * D x
  have hg : Continuous g := φ.smooth.continuous.mul (by unfold D E; fun_prop)
  have hk : HasCompactSupport g := φ.compact.mul_right (f' := D)
  have hi : Integrable (fun x => g x ^ 2) volume := by
    simp only [sq]
    exact (hg.mul hg).integrable_of_hasCompactSupport (hk.mul_left (f := g))
  let A := ∫⁻ x, ‖g x ^ 2‖ₑ
  have hA : A ≠ ∞ := (hasFiniteIntegral_iff_eNorm.mp hi.hasFiniteIntegral).ne
  have hm := (hp.stopField hτ).measurable_zeroExtend
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine ⟨(hm.pow_const 2).aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  rw [(hp.stopField hτ).totalEnergy_eq]
  let S := Ioc (0:ℝ) (T:ℝ)
  have hfin : (∫⁻ _ : Ω, ∫⁻ s : ℝ, S.indicator (fun _ => A) s ∂volume ∂P) < ∞ := by
    rw [lintegral_indicator measurableSet_Ioc,setLIntegral_const,lintegral_const,measure_univ,mul_one]
    exact (ENNReal.mul_ne_top hA measure_Ioc_lt_top.ne).lt_top
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
  filter_upwards [ht,hloc] with ω htω hw
  apply lintegral_mono
  intro q
  by_cases hq : 0 < q.toNNReal ∧ (q.toNNReal : WithTop ℝ≥0) ≤ τ ω
  · have hqt := WithTop.coe_le_coe.mp (hq.2.trans htω)
    have hs : q ∈ S := ⟨Real.toNNReal_pos.mp hq.1,Real.toNNReal_le_iff_le_coe.mp hqt⟩
    rw [indicator_of_mem hs]
    apply lintegral_mono
    intro x
    have hval := hw q.toNNReal hqt hq.2 x
    unfold temWeight at hval
    rw [neg_mul,exp_neg,inv_mul_eq_div] at hval
    have hz : |u q.toNNReal ω x| ≤ n*E x := (div_le_iff₀ (exp_pos _)).mp hval
    have hσ : |σ (q.toNNReal,x,u q.toNNReal ω x)| ≤ D x :=
      (le_add_of_nonneg_left (abs_nonneg _)).trans ((hb.growth q.toNNReal hqt x _).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hz) C.property))
    simp only [zeroExtendField,ite_eq_left hs.1.le,stopField,ite_eq_left hq,testedDiffusion,
      Real.eNorm_eq_ofReal (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    apply sq_le_sq.mpr
    rw [abs_mul,show g x = φ x * D x from rfl,abs_mul]
    exact mul_le_mul_of_nonneg_left (hσ.trans (le_abs_self _)) (abs_nonneg _)
  · have he (x : ℝ) :
        zeroExtendField (stopField τ (testedDiffusion σ u φ)) (q,ω,x) = 0 := by
      simp only [zeroExtendField,stopField,ite_eq_right hq,ite_self]
    simp [he]

variable [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}

/-- Fixed-test part of Lemma 2.4 in its square-integrable form. Each φ
has a continuous martingale version and one event for all times. -/
theorem WeakSolution.heatContinuation_L2 (hu : WeakSolution W b σ f u)
    (hτ : IsStoppingTime F τ) (ht : ∀ᵐ ω ∂P, τ ω ≤ ↑T) (hH : ConditionH b σ)
    (κ : PositiveExponent)
    (hloc : ∀ᵐ ω ∂P, ∀ q ≤ T, (q : WithTop ℝ≥0) ≤ τ ω →
      ∀ y, temWeight κ y * |u q ω y| ≤ n) (φ : SmoothTest) :
    ∃ hf : MemLp (zeroExtendField (stopField τ (testedDiffusion σ u φ))) 2
        (volume.prod (P.prod volume)), ∃ Y : ℝ≥0 → Ω → ℝ, Martingale Y F P ∧
      (∀ t, Y t =ᵐ[P] (integralUpTo W ((hu.domain φ).predictable.stopField hτ) hf t : Ω → ℝ)) ∧
      (∀ ω, Continuous (fun t => Y t ω)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        IntegrableOn (continuedWeakDrift τ b u φ ω) (Ioc (0:ℝ) t) ∧
        spacePair (heatContinuation τ u t ω) φ.val = spacePair f φ.val +
          (∫ q in Ioc (0:ℝ) t, continuedWeakDrift τ b u φ ω q) + Y t ω := by
  have hf := stoppedTest_memLp φ (hu.domain φ).predictable hτ ht hH κ hloc
  have hp := (hu.domain φ).predictable.stopField hτ
  obtain ⟨Y,hm,he,hc,_⟩ := exists_continuous_compensated W hp hf
  refine ⟨hf,Y,hm,he,hc,?_⟩
  filter_upwards [hu.heatContinuation_equation hτ φ,
    localIntegral_eq_continuous_version W hp ((hu.domain φ).localL2.stop τ) hf hc he]
    with ω hw hi t
  exact ⟨(hw t).1,(hw t).2.trans (congrArg (_ + ·) (hi t))⟩

end SheTheorem
