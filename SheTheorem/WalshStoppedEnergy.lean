module
public import SheTheorem.LocalWalshEnergy

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {H : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}
    (W : WhiteNoise P F) (h : PredictableField F H) (hL : LocallySquareIntegrable P H)
    (hτ : IsStoppingTime F τ)
    (hf : MemLp (zeroExtendField (stopField τ H)) 2 (volume.prod (P.prod volume)))

/-- The two orders of stopping give identical fields. -/
theorem stopField_comm (τ σ : Ω → WithTop ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) :
    stopField τ (stopField σ H) = stopField σ (stopField τ H) := by
  funext t ω x
  simp only [stopField]
  split_ifs <;> simp_all

/-- Whenever a stopped integrand belongs to L², the stopped local integral
is its ordinary integral. No integrability beyond the stop is required. -/
theorem stopped_localIntegral_ae (t : ℝ≥0) :
    stoppedProcess (localIntegral W h hL) τ t =ᵐ[P]
      (integralUpTo W (h.stopField hτ) hf t : Ω → ℝ) := by
  let X := localIntegral W h hL
  obtain ⟨Y,_,hy,hc,_⟩ := exists_continuous_compensated W (h.stopField hτ) hf
  have hx := (localIntegral_spec W h hL).1
  have he (n : ℕ) :
      stoppedProcess (stoppedProcess X (energyStop H n)) τ t =ᵐ[P]
        stoppedProcess Y (energyStop H n) t := by
    let hn := h.isStoppingTime_energyStop n
    have e : integralUpTo W ((h.stopField hn).stopField hτ)
        (stopField_memLp hτ (h.memLp_energyStop n)) t =
        integralUpTo W ((h.stopField hτ).stopField hn) (stopField_memLp hn hf) t := by
      congr 1
      exact stopField_comm _ _ _
    have h₁ := integralUpTo_stopped_ae W (h.stopField hn) (h.memLp_energyStop n) hτ
      (hx.2 n) (continuous_stopped_path (energyStop H n) hx.1) t
    rw [e] at h₁
    exact h₁.symm.trans (integralUpTo_stopped_ae W (h.stopField hτ) hf hn hy hc t)
  refine EventuallyEq.trans ?_ (hy t)
  filter_upwards [(hL.isLocalizingSequence h).tendsto_top,ae_all_iff.mpr he] with ω hm ha
  obtain ⟨n,hn⟩ := (hm.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
  have he' := ha n
  rw [stoppedProcess_stoppedProcess,inf_comm,← stoppedProcess_stoppedProcess,
    stoppedProcess_eq_of_le hn.le,stoppedProcess_eq_of_le hn.le] at he'
  exact he'

include hτ hf in
theorem stopped_localIntegral_martingales :
    Martingale (stoppedProcess (localIntegral W h hL) τ) F P ∧
    Martingale (stoppedProcess (compensatedSquare H (localIntegral W h hL)) τ) F P := by
  have he := stopped_localIntegral_ae W h hL hτ hf
  have hm := integralProcess_martingale W (h.stopField hτ) hf
  have hv (t) := (he t).trans (integralProcess_ae W (h.stopField hτ) hf t)
  have hx : Martingale (stoppedProcess (localIntegral W h hL) τ) F P := by
    apply hm.congr _ (fun t => (hv t).symm)
    intro t
    apply Measurable.stronglyMeasurable
    intro S hS
    apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) ((hm.1 t).measurable hS)
    filter_upwards [hv t] with ω hω
    exact show stoppedProcess (localIntegral W h hL) τ t ω ∈ S ↔ _ from by rw [hω]; rfl
  rw [compensatedSquare_stop]
  exact ⟨hx,compensatedSquare_martingale W (h.stopField hτ) hf hx he⟩

theorem localIntegral_finite_horizon (T : ℝ≥0)
    (hT : MemLp (zeroExtendField (timeWindow 0 T H)) 2 (volume.prod (P.prod volume))) :
    Martingale (stoppedProcess (localIntegral W h hL) (fun _ => ↑T)) F P ∧
    Martingale (stoppedProcess (compensatedSquare H (localIntegral W h hL))
      (fun _ => ↑T)) F P := by
  apply stopped_localIntegral_martingales W h hL (isStoppingTime_const _ _)
  rw [stopField_const]
  exact hT

end SheTheorem
