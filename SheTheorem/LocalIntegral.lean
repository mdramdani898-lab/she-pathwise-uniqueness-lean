module

public import SheTheorem.StoppingConsistency
public import SheTheorem.EnergyLocalization

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace SheTheorem

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 m}
variable {τ : ℕ → Ω → WithTop ℝ≥0} {Y : ℕ → ℝ≥0 → Ω → ℝ}

private theorem martingale_of_modification [F.IsComplete P] {X Z : ℝ≥0 → Ω → ℝ}
    (h : Martingale X F P) (he : ∀ t, Z t =ᵐ[P] X t) : Martingale Z F P := by
  apply h.congr _ fun t => (he t).symm
  intro t
  apply Measurable.stronglyMeasurable
  intro S hS
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) ((h.1 t).measurable hS)
  filter_upwards [he t] with ω hω
  exact show Z t ω ∈ S ↔ X t ω ∈ S from by rw [hω]

/-- Glue compatible continuous martingales. A single exceptional set is used for every
level and every time. On that set the entire path is defined to be zero. -/
theorem glue_continuous_martingales [F.IsComplete P]
    (hτ : IsLocalizingSequence F τ P) (hM : ∀ n, Martingale (Y n) F P)
    (hc : ∀ n ω, Continuous (fun t => Y n t ω))
    (hz : ∀ n, ∀ᵐ ω ∂P, Y n 0 ω = 0)
    (hcompat : ∀ᵐ ω ∂P, ∀ n k : ℕ, n ≤ k → ∀ t, Y n t ω = stoppedProcess (Y k) (τ n) t ω) :
    ∃ X : ℝ≥0 → Ω → ℝ, X 0 = 0 ∧ (∀ ω, Continuous (fun t => X t ω)) ∧
      StronglyAdapted F X ∧ Locally (fun Z => Martingale Z F P) F X P ∧
      (∀ n, Martingale (stoppedProcess X (τ n)) F P) ∧
      ∀ᵐ ω ∂P, ∀ n t, stoppedProcess X (τ n) t ω = Y n t ω := by
  classical
  let G := {ω | Tendsto (fun n => τ n ω) atTop (𝓝 ⊤) ∧
    (∀ n, Y n 0 ω = 0) ∧ ∀ n k : ℕ, n ≤ k → ∀ t, Y n t ω = stoppedProcess (Y k) (τ n) t ω}
  have hg : ∀ᵐ ω ∂P, ω ∈ G := by
    filter_upwards [hτ.tendsto_top,ae_all_iff.mpr hz,hcompat] with ω h₁ h₂ h₃ using ⟨h₁,h₂,h₃⟩
  let X (t : ℝ≥0) (ω : Ω) := if ω ∈ G then limUnder atTop (fun n => Y n t ω) else 0
  have hpatch (ω) (hω : ω ∈ G) (t : ℝ≥0) (n : ℕ) (hn : (t : WithTop ℝ≥0) ≤ τ n ω) :
      X t ω = Y n t ω := by
    simp only [X,ite_eq_left hω]
    apply Tendsto.limUnder_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with k hk
    exact (hω.2.2 n k hk t).trans (stoppedProcess_eq_of_le hn)
  have hcover (ω) (hω : ω ∈ G) (t : ℝ≥0) :
      ∀ᶠ n in atTop, (t : WithTop ℝ≥0) < τ n ω :=
    hω.1.eventually (lt_mem_nhds (WithTop.coe_lt_top t))
  have hzero : X 0 = 0 := by
    funext ω
    by_cases hω : ω ∈ G
    · obtain ⟨n,hn⟩ := (hcover ω hω 0).exists
      exact (hpatch ω hω 0 n hn.le).trans (hω.2.1 n)
    · simp [X,hω]
  have hcont (ω) : Continuous (fun t => X t ω) := by
    by_cases hω : ω ∈ G
    · apply continuous_iff_continuousAt.mpr
      intro t
      obtain ⟨n,hn⟩ := (hcover ω hω t).exists
      apply (hc n ω).continuousAt.congr
      filter_upwards [WithTop.continuous_coe.continuousAt.eventually (gt_mem_nhds hn)] with u hu
      exact (hpatch ω hω u n (le_of_lt hu)).symm
    · simp [X,hω,continuous_const]
  have hstop : ∀ᵐ ω ∂P, ∀ n t, stoppedProcess X (τ n) t ω = Y n t ω := by
    filter_upwards [hg] with ω hω n t
    obtain ⟨k,hk,ht⟩ := ((eventually_ge_atTop n).and (hcover ω hω t)).exists
    rw [hω.2.2 n k hk t]
    let u := min (t : WithTop ℝ≥0) (τ n ω)
    have hu : u ≠ ⊤ := ((min_le_left ..).trans_lt (WithTop.coe_lt_top t)).ne
    have hut : u.untopA ≤ t := (WithTop.untopA_le_iff hu).mpr (min_le_left ..)
    exact hpatch ω hω u.untopA k ((WithTop.coe_le_coe.mpr hut).trans ht.le)
  have hm (n) : Martingale (stoppedProcess X (τ n)) F P :=
    martingale_of_modification (hM n) fun t => hstop.mono fun _ he => he n t
  have had : StronglyAdapted F X := by
    intro t
    apply stronglyMeasurable_of_tendsto atTop (fun n => (hm n).1 t)
    apply tendsto_pi_nhds.mpr
    intro ω
    apply tendsto_const_nhds.congr'
    by_cases hω : ω ∈ G
    · filter_upwards [hcover ω hω t] with n hn
      exact (stoppedProcess_eq_of_le hn.le).symm
    · exact .of_forall fun _ => by simp [stoppedProcess,X,hω]
  refine ⟨X,hzero,hcont,had,⟨τ,hτ,fun n => ?_⟩,hm,hstop⟩
  have he : stoppedProcess (fun i => {ω | ⊥ < τ n ω}.indicator (X i)) (τ n) =
      stoppedProcess X (τ n) := by
    funext t ω
    rw [stoppedProcess_indicator_comm]
    by_cases ha : ⊥ < τ n ω
    · exact indicator_of_mem ha _
    · have hb : τ n ω = ⊥ := le_bot_iff.mp (le_of_not_gt ha)
      rw [indicator_of_notMem ha]
      unfold stoppedProcess
      rw [hb,min_eq_right bot_le]
      exact (congrFun hzero ω).symm
  rw [he]
  exact hm n

variable [IsProbabilityMeasure P] [F.IsRightContinuous]
variable {H : ℝ≥0 → Ω → ℝ → ℝ} (W : WhiteNoise P F) (h : PredictableField F H)

/-- All levels agree on one event, including self-stopping at the same level. -/
theorem energy_integral_compatible
    (hY : ∀ n t, Y n t =ᵐ[P] (integralUpTo W (h.stopField (h.isStoppingTime_energyStop n))
      (h.memLp_energyStop n) t : Ω → ℝ))
    (hc : ∀ n ω, Continuous (fun t => Y n t ω)) :
    ∀ᵐ ω ∂P, ∀ n k : ℕ, n ≤ k → ∀ t,
      Y n t ω = stoppedProcess (Y k) (energyStop H n) t ω := by
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro k
  by_cases hn : n ≤ k
  · have hs := h.isStoppingTime_energyStop n
    have hk := h.stopField (h.isStoppingTime_energyStop k)
    have hfk := h.memLp_energyStop (P := P) k
    have he (t) : integralUpTo W (hk.stopField hs) (stopField_memLp hs hfk) t =
        integralUpTo W (h.stopField hs) (h.memLp_energyStop n) t := by
      congr 1
      exact stopField_stopField (energyStop_mono H hn)
    have hZ (t) : Y n t =ᵐ[P] (integralUpTo W (hk.stopField hs)
        (stopField_memLp hs hfk) t : Ω → ℝ) := by rw [he]; exact hY n t
    filter_upwards [integral_stopped_indistinguishable W hk hfk hs (hY k) (hc k) hZ (hc n)]
      with ω hω _ using hω
  · exact ae_of_all _ fun _ hnk => (hn hnk).elim

/-- The stopped L² identities identify the local integral independently of the
particular continuous versions used to construct it. -/
def IsLocalIntegral (W : WhiteNoise P F) (h : PredictableField F H)
    (X : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ ω, Continuous (fun t => X t ω)) ∧
    ∀ n t, stoppedProcess X (energyStop H n) t =ᵐ[P]
      (integralUpTo W (h.stopField (h.isStoppingTime_energyStop n))
        (h.memLp_energyStop n) t : Ω → ℝ)

variable (hL : LocallySquareIntegrable P H)
include hL in
theorem exists_localIntegral [F.IsComplete P] :
    ∃ X : ℝ≥0 → Ω → ℝ, IsLocalIntegral W h X ∧ X 0 = 0 ∧
      StronglyAdapted F X ∧ Locally (fun Z => Martingale Z F P) F X P ∧
      ∀ n, Martingale (stoppedProcess X (energyStop H n)) F P := by
  obtain ⟨hτ,Y,hY⟩ := exists_energy_martingales W h hL
  have hc := fun n => (hY n).2.2
  have he := fun n => (hY n).2.1
  have hz (n) : ∀ᵐ ω ∂P, Y n 0 ω = 0 := by
    have h0 := he n 0
    rw [integralUpTo_zero] at h0
    exact h0.trans (Lp.coeFn_zero ℝ 2 P)
  obtain ⟨X,h0,hC,hA,hloc,hm,hstop⟩ := glue_continuous_martingales hτ
    (fun n => (hY n).1) hc hz (energy_integral_compatible W h he hc)
  exact ⟨X,⟨hC,fun n t => EventuallyEq.trans (hstop.mono fun _ hw => hw n t) (he n t)⟩,h0,hA,hloc,hm⟩

include hL in
theorem localIntegral_unique {X Z : ℝ≥0 → Ω → ℝ}
    (hX : IsLocalIntegral W h X) (hZ : IsLocalIntegral W h Z) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Z t ω := by
  have he (n t) := (hX.2 n t).trans (hZ.2 n t).symm
  filter_upwards [(hL.isLocalizingSequence h).tendsto_top,
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => he n (TopologicalSpace.denseSeq ℝ≥0 i)]
    with ω hω hnt
  refine congrFun ((TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer (hX.1 ω)
    (hZ.1 ω) (funext fun i => ?_))
  let t := TopologicalSpace.denseSeq ℝ≥0 i
  obtain ⟨n,hn⟩ := (hω.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
  exact (stoppedProcess_eq_of_le hn.le).symm.trans
    ((hnt n i).trans (stoppedProcess_eq_of_le hn.le))

variable [F.IsComplete P]

/-- Continuous local white-noise integral on the original filtered space. -/
def localIntegral (hL : LocallySquareIntegrable P H) : ℝ≥0 → Ω → ℝ :=
  (exists_localIntegral W h hL).choose

theorem localIntegral_spec :
    IsLocalIntegral W h (localIntegral W h hL) ∧ localIntegral W h hL 0 = 0 ∧
    StronglyAdapted F (localIntegral W h hL) ∧
    Locally (fun Z => Martingale Z F P) F (localIntegral W h hL) P ∧
    ∀ n, Martingale (stoppedProcess (localIntegral W h hL) (energyStop H n)) F P :=
  (exists_localIntegral W h hL).choose_spec

/-- On globally square-integrable inputs the local construction recovers any
continuous version of the original L² integral, simultaneously at all times. -/
theorem localIntegral_eq_continuous_version
    (hf : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume)))
    {X : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous (fun t => X t ω))
    (he : ∀ t, X t =ᵐ[P] (integralUpTo W h hf t : Ω → ℝ)) :
    ∀ᵐ ω ∂P, ∀ t, localIntegral W h hL t ω = X t ω := by
  apply localIntegral_unique W h hL (localIntegral_spec W h hL).1
  exact ⟨hc,fun n t => (integralUpTo_stopped_ae W h hf
    (h.isStoppingTime_energyStop n) he hc t).symm⟩

end SheTheorem
