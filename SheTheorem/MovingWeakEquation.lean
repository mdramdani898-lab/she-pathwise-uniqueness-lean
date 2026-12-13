module
public import SheTheorem.MovingDrift

@[expose] public section
open Topology Filter MeasureTheory Set Real
open scoped NNReal
noncomputable section
namespace SheTheorem
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {S T : ℝ≥0}
    {u : SolutionField Ω} {τ : Ω → WithTop ℝ≥0} {b σ : Coefficient} {f : CTem}
    [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}

theorem MovingTest.rate_eq (η : MovingTest T) (τ : Ω → WithTop ℝ≥0) (b : Coefficient)
    (u : SolutionField Ω) (ω : Ω) (q : ℝ) :
    η.rate τ b u none ω q =
      (1/2:ℝ) * spacePair (heatContinuation τ u q.toNNReal ω) (η.slice q).second +
      spacePair (stopField τ (driftSlice b u) q.toNNReal ω) (η.slice q).val +
      spacePair (heatContinuation τ u q.toNNReal ω) (η.dt q) := rfl

omit [IsProbabilityMeasure P] in
private theorem joint_ae {v : SolutionField Ω} (h : TemperedPaths P v) :
    ∀ᵐ ω ∂P, Continuous (fun p : ℝ × ℝ => v p.1.toNNReal ω p.2) := by
  filter_upwards [h] with ω hw
  obtain ⟨g,hg,he⟩ := hw
  simp only [he]
  exact (CTem.continuous_path_eval hg).comp
    ((continuous_real_toNNReal.comp continuous_fst).prodMk continuous_snd)

/-- Lemma 2.13 for the actual stopped heat continuation of Lemma 2.4.
For each fixed deterministic horizon and test, the a.s. identity uses
the Walsh L² class at the terminal time. No simultaneous choice for
uncountably many tests or horizons is asserted. -/
theorem WeakSolution.heatContinuation_moving (hu : WeakSolution W b σ f u)
    (hτ : IsStoppingTime F τ) (ht : ∀ᵐ ω ∂P, τ ω ≤ ↑S) (hB : BorelCoefficients b σ)
    (hH : ConditionH b σ) {n : ℝ} (κ : PositiveExponent)
    (hloc : ∀ᵐ ω ∂P, ∀ q ≤ S, (q : WithTop ℝ≥0) ≤ τ ω →
      ∀ y, temWeight κ y * |u q ω y| ≤ n) (η : MovingTest T) :
    ∃ hi : MemLp (zeroExtendField (η.noise (stoppedDiffusion τ σ u) none)) 2
        (volume.prod (P.prod volume)),
      ∀ᵐ ω ∂P, IntegrableOn (η.rate τ b u none ω) (Ioc (0:ℝ) T) ∧
        spacePair (heatContinuation τ u T ω) (η.slice T).val =
          spacePair f (η.slice 0).val + (∫ q in Ioc (0:ℝ) T, η.rate τ b u none ω q) +
          integralUpTo W (η.pred (hu.predictable.stoppedDiffusion hτ hB.2) none) hi T ω := by
  let B := stoppedDiffusion τ σ u
  have hp := η.pred (hu.predictable.stoppedDiffusion hτ hB.2)
  obtain ⟨D,hD,hbound⟩ := η.dominate (P := P) (τ := τ) (σ := σ) (u := u)
    (fun χ => stoppedTest_memLp χ (hu.domain χ).predictable hτ ht hH κ hloc)
  have hi (i) : MemLp (zeroExtendField (η.noise B i)) 2 (volume.prod (P.prod volume)) :=
    hD.of_le (hp i).measurable_zeroExtend.aestronglyMeasurable (Eventually.of_forall (hbound i))
  have hz := integralUpTo_dominated W (T := T) (fun k => hp (some k)) (hp none)
    (fun k => hi (some k)) (hi none) hD (fun k => Eventually.of_forall (hbound (some k))) (Eventually.of_forall (hbound none))
    (η.noise_limit B)
  obtain ⟨j,hj,hL⟩ := (tendstoInMeasure_of_tendsto_Lp hz).exists_seq_tendsto_ae
  refine ⟨hi none,?_⟩
  filter_upwards [hL,joint_ae hu.paths,joint_ae (hu.heatContinuation_regular hτ).2.2.1,
    ae_all_iff.mpr fun k => hu.moving_partition hτ ht hH κ hloc η k (hp (some k)) (hi (some k))]
    with ω hω hU hV hmesh
  obtain ⟨hI,hl⟩ := η.rate_limit ω hU hV hB.1 hH (fun k => (hmesh k).1)
  refine ⟨hI,?_⟩
  have hlim := ((hl.comp hj.tendsto_atTop).const_add (spacePair f (η.slice 0).val)).add hω
  exact tendsto_nhds_unique (tendsto_const_nhds.congr (fun k => (hmesh (j k)).2)) hlim

end SheTheorem
