module
public import SheTheorem.MovingNoise

@[expose] public section
open Topology Filter MeasureTheory Set Real
open scoped NNReal
noncomputable section
namespace SheTheorem
open TestMesh
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {S T : ℝ≥0}
    {u : SolutionField Ω} {τ : Ω → WithTop ℝ≥0} {b σ : Coefficient} {f : CTem}

def MovingTest.rate (η : MovingTest T) (τ : Ω → WithTop ℝ≥0) (b : Coefficient)
    (u : SolutionField Ω) (i : Option ℕ) (ω : Ω) (q : ℝ) :=
  continuedWeakDrift τ b u (η.slice (MovingTest.sample T i q)) ω q +
    spacePair (heatContinuation τ u (i.elim q (fun k => right T k q)).toNNReal ω) (η.dt q)

variable [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}

private theorem partition_step (hu : WeakSolution W b σ f u)
    (hτ : IsStoppingTime F τ) (ht : ∀ᵐ ω ∂P, τ ω ≤ ↑S) (hH : ConditionH b σ)
    {n : ℝ} (κ : PositiveExponent)
    (hloc : ∀ᵐ ω ∂P, ∀ q ≤ S, (q : WithTop ℝ≥0) ≤ τ ω →
      ∀ y, temWeight κ y * |u q ω y| ≤ n)
    (η : MovingTest T) (k : ℕ) {j : ℕ} (hj : j ≤ k)
    (hp : PredictableField F (η.noise (stoppedDiffusion τ σ u) (some k)))
    (hi : MemLp (zeroExtendField (η.noise (stoppedDiffusion τ σ u) (some k))) 2
      (volume.prod (P.prod volume))) :
    let a := node T k j
    let c := node T k (j+1)
    let Z := integralUpTo W hp hi
    ∀ᵐ ω ∂P, IntegrableOn (η.rate τ b u (some k) ω) (Ioc a c) ∧
      spacePair (heatContinuation τ u c.toNNReal ω) (η.slice c).val -
        spacePair (heatContinuation τ u a.toNNReal ω) (η.slice a).val =
        (∫ q in Ioc a c, η.rate τ b u (some k) ω q) + (Z c.toNNReal ω - Z a.toNNReal ω) := by
  intro a c Z
  have ha : 0 ≤ a := nonneg _ _ _
  have hc : 0 ≤ c := nonneg _ _ _
  have hac : a ≤ c := TestMesh.mono T k (Nat.le_succ j)
  have hct : c ≤ T := le_end T k (Nat.succ_le_succ hj)
  let φ := η.slice a
  obtain ⟨hf,Y,_,he,_,hw⟩ := hu.heatContinuation_L2 hτ ht hH κ hloc φ
  have hwin := integralUpTo_sub_congr_event W hp hi
    ((hu.domain φ).predictable.stopField hτ) hf (Real.toNNReal_mono hac)
    (MeasurableSet.univ (m := F a.toNNReal)) (by
      intro ω _ q hq x
      have hq' : (q:ℝ) ∈ Ioc a c := by
        change (a.toNNReal : ℝ) < q ∧ (q:ℝ) ≤ c.toNNReal at hq
        rwa [Real.coe_toNNReal _ ha,Real.coe_toNNReal _ hc] at hq
      have hqT : q ∈ Ioc 0 T := ⟨ha.trans_lt hq'.1,hq'.2.trans hct⟩
      rw [stop_test]
      simp only [MovingTest.noise,timeWindow,ite_eq_left hqT,MovingTest.sample,(cell k hj hq').1]
      rfl)
  filter_upwards [hw,he a.toNNReal,he c.toNNReal,hwin,
    (hu.heatContinuation_regular hτ).2.2.1] with ω hω h₁ h₂ h₃ hpath
  obtain ⟨v,_,hv⟩ := hpath
  have hg : Continuous (heatContinuation τ u c.toNNReal ω) := by
    rw [show heatContinuation τ u c.toNNReal ω = (v c.toNNReal).toContinuousMap from
      funext (hv _)]
    exact (v _).toContinuousMap.continuous
  obtain ⟨hd,hD⟩ := η.frozen hg ha hac hct
  have hA := hω a.toNNReal
  have hC := hω c.toNNReal
  rw [Real.coe_toNNReal _ ha,h₁] at hA
  rw [Real.coe_toNNReal _ hc,h₂] at hC
  have hI := hC.1.mono_set (Ioc_subset_Ioc ha le_rfl)
  have hR : EqOn (η.rate τ b u (some k) ω)
      (fun q => continuedWeakDrift τ b u φ ω q +
        spacePair (heatContinuation τ u c.toNNReal ω) (η.dt q)) (Ioc a c) := by
    intro q hq
    simp only [MovingTest.rate,MovingTest.sample,Option.elim_some,(cell k hj hq).1,(cell k hj hq).2]
    rfl
  refine ⟨(hI.add hd).congr_fun hR.symm measurableSet_Ioc,?_⟩
  have hs := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hA.1 hI
  rw [Ioc_union_Ioc_eq_Ioc ha hac] at hs
  rw [setIntegral_congr_fun measurableSet_Ioc hR,integral_add hI hd,hD,h₃ (mem_univ ω)]
  rw [hC.2,hs,hA.2]
  abel

/-- The exact telescoping equality with left-frozen test and right-frozen
path. Only finitely many fixed-test identities are used on each mesh. -/
theorem WeakSolution.moving_partition (hu : WeakSolution W b σ f u)
    (hτ : IsStoppingTime F τ) (ht : ∀ᵐ ω ∂P, τ ω ≤ ↑S) (hH : ConditionH b σ)
    {n : ℝ} (κ : PositiveExponent)
    (hloc : ∀ᵐ ω ∂P, ∀ q ≤ S, (q : WithTop ℝ≥0) ≤ τ ω →
      ∀ y, temWeight κ y * |u q ω y| ≤ n)
    (η : MovingTest T) (k : ℕ)
    (hp : PredictableField F (η.noise (stoppedDiffusion τ σ u) (some k)))
    (hi : MemLp (zeroExtendField (η.noise (stoppedDiffusion τ σ u) (some k))) 2
      (volume.prod (P.prod volume))) :
    ∀ᵐ ω ∂P, IntegrableOn (η.rate τ b u (some k) ω) (Ioc (0:ℝ) T) ∧
      spacePair (heatContinuation τ u T ω) (η.slice T).val =
        spacePair f (η.slice 0).val + (∫ q in Ioc (0:ℝ) T, η.rate τ b u (some k) ω q) +
        integralUpTo W hp hi T ω := by
  have aux (j : ℕ) (hj : j ≤ k+1) :
      ∀ᵐ ω ∂P, IntegrableOn (η.rate τ b u (some k) ω) (Ioc 0 (node T k j)) ∧
        spacePair (heatContinuation τ u (node T k j).toNNReal ω) (η.slice (node T k j)).val =
          spacePair f (η.slice 0).val + (∫ q in Ioc 0 (node T k j), η.rate τ b u (some k) ω q) +
          integralUpTo W hp hi (node T k j).toNNReal ω := by
    induction j with
    | zero =>
      filter_upwards [(hu.heatContinuation_regular hτ).2.2.2] with ω hω
      simp [show heatContinuation τ u 0 ω = f.toContinuousMap from funext hω]
    | succ j ih =>
      filter_upwards [ih (Nat.le_of_succ_le hj),
        partition_step hu hτ ht hH κ hloc η k (Nat.le_of_succ_le_succ hj) hp hi] with ω h₁ h₂
      have hac := TestMesh.mono T k (Nat.le_succ j)
      have hs := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h₁.1 h₂.1
      have hI := h₁.1.union h₂.1
      rw [Ioc_union_Ioc_eq_Ioc (nonneg _ _ _) hac] at hs hI
      refine ⟨hI,?_⟩
      rw [hs,← sub_add_cancel (spacePair _ _) (spacePair (heatContinuation τ u
        (node T k j).toNNReal ω) (η.slice (node T k j)).val),h₂.2,h₁.2]
      abel
  simpa only [node_end,Real.toNNReal_coe] using aux (k+1) le_rfl

end SheTheorem
