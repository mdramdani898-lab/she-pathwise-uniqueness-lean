module
public import SheTheorem.WalshEnergy
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ → ℝ}

/-- Stopping commutes pointwise with energy, also for infinite stopping times. -/
theorem pathEnergy_stopField (τ : Ω → WithTop ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) :
    pathEnergy (stopField τ H) = stoppedProcess (pathEnergy H) τ := by
  funext t ω
  let u := min (t : WithTop ℝ≥0) (τ ω)
  have hu : u ≠ ⊤ := ((min_le_left ..).trans_lt (WithTop.coe_lt_top t)).ne
  change (∫⁻ s in Ioc (0:ℝ) t, spatialEnergy (stopField τ H) ω s) =
    ∫⁻ s in Ioc (0:ℝ) u.untopA, spatialEnergy H ω s
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro s
  have he : s ∈ Ioc (0:ℝ) u.untopA ↔
      s ∈ Ioc (0:ℝ) t ∧ (0 < s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ τ ω) := by
    rw [mem_Ioc,← Real.toNNReal_le_iff_le_coe,WithTop.le_untopA_iff hu]
    simp only [u,le_min_iff,WithTop.coe_le_coe,Real.toNNReal_le_iff_le_coe,
      Real.toNNReal_pos,mem_Ioc]
    tauto
  simp only [indicator,he,spatialEnergy,stopField]
  split_ifs <;> simp_all

theorem realEnergy_stopField (τ : Ω → WithTop ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) :
    realEnergy (stopField τ H) = stoppedProcess (realEnergy H) τ := by
  funext t ω
  unfold realEnergy
  rw [pathEnergy_stopField]
  rfl

theorem compensatedSquare_stop (τ : Ω → WithTop ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ)
    (X : ℝ≥0 → Ω → ℝ) :
    stoppedProcess (compensatedSquare H X) τ =
      compensatedSquare (stopField τ H) (stoppedProcess X τ) := by
  unfold compensatedSquare
  rw [realEnergy_stopField]
  rfl

theorem PredictableField.measurable_spatialEnergy (h : PredictableField F H) (ω : Ω) :
    Measurable (spatialEnergy H ω) := by
  have ht : Measurable (fun z : ℝ × ℝ => (z.1.toNNReal,ω)) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_const
  have hm : Measurable (fun p : ℝ × ℝ => H p.1.toNNReal ω p.2) :=
    h.comp ((ht.mono le_rfl (predictable_le_ambient F)).prodMk measurable_snd)
  exact (hm.pow_const 2).eNorm.lintegral_prod_right'

/-- A single full-measure event gives continuity and monotonicity on all
finite intervals. No finiteness assumption is made on exceptional paths. -/
theorem realEnergy_regular (h : PredictableField F H) (hL : LocallySquareIntegrable P H) :
    ∀ᵐ ω ∂P, (∀ t, pathEnergy H t ω ≠ ∞) ∧ Monotone (fun t => realEnergy H t ω) ∧
      Continuous (fun t => realEnergy H t ω) := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => hL n)] with ω hn
  have hfin (t : ℝ≥0) : pathEnergy H t ω ≠ ∞ := by
    obtain ⟨n,hnt⟩ := exists_nat_gt t
    exact ne_top_of_le_ne_top (hn n) (pathEnergy_mono H ω hnt.le)
  refine ⟨hfin,fun s t hs => ENNReal.toReal_mono (hfin t) (pathEnergy_mono H ω hs),?_⟩
  let g (s : ℝ) := (spatialEnergy H ω s).toReal
  have hm := h.measurable_spatialEnergy ω
  have he : (fun t => realEnergy H t ω) = fun t : ℝ≥0 => ∫ s in Ioc (0:ℝ) t, g s := by
    funext t
    exact (integral_toReal hm.aemeasurable (ae_lt_top hm (hfin t))).symm
  rw [he, continuous_iff_continuousAt]
  intro t
  let b := t+1
  have ht : t < b := lt_add_one t
  have hi : IntegrableOn g (Icc (0:ℝ) b) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact integrable_toReal_of_lintegral_ne_top hm.aemeasurable (hfin b)
  have hc := intervalIntegral.continuousOn_primitive hi (t:ℝ) ⟨t.property,ht.le⟩
  have hl : Tendsto (fun a : ℝ≥0 => (a:ℝ)) (𝓝 t) (𝓝[Icc (0:ℝ) b] (t:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨NNReal.continuous_coe.tendsto _, (eventually_lt_nhds ht).mono
      fun a ha => ⟨a.property,ha.le⟩⟩
  exact hc.tendsto.comp hl

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    (W : WhiteNoise P F) (h : PredictableField F H) (hL : LocallySquareIntegrable P H)

theorem stopped_localIntegral_compensated (n : ℕ) :
    Martingale (stoppedProcess (compensatedSquare H (localIntegral W h hL)) (energyStop H n))
      F P := by
  rw [compensatedSquare_stop]
  have hs := localIntegral_spec W h hL
  exact compensatedSquare_martingale W (h.stopField (h.isStoppingTime_energyStop n))
    (h.memLp_energyStop n) (hs.2.2.2.2 n) (hs.1.2 n)

theorem localIntegral_compensated_localMartingale :
    Locally (fun Z => Martingale Z F P) F (compensatedSquare H (localIntegral W h hL)) P := by
  refine ⟨energyStop H,hL.isLocalizingSequence h,fun n => ?_⟩
  let X := compensatedSquare H (localIntegral W h hL)
  have hz : X 0 = 0 := by
    funext ω
    simp [X,compensatedSquare,(localIntegral_spec W h hL).2.1]
  have he : stoppedProcess (fun i => {ω | ⊥ < energyStop H n ω}.indicator (X i))
      (energyStop H n) = stoppedProcess X (energyStop H n) := by
    funext t ω
    rw [stoppedProcess_indicator_comm]
    by_cases ha : ⊥ < energyStop H n ω
    · exact indicator_of_mem ha _
    · have hb : energyStop H n ω = ⊥ := le_bot_iff.mp (le_of_not_gt ha)
      rw [indicator_of_notMem ha]
      unfold stoppedProcess
      rw [hb,min_eq_right bot_le]
      exact (congrFun hz ω).symm
  rw [he]
  exact stopped_localIntegral_compensated W h hL n

end SheTheorem
