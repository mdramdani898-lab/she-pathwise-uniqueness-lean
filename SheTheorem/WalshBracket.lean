module
public import SheTheorem.WalshStoppedEnergy
public import SheTheorem.PredictableRead

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ → ℝ}

/-- The canonical real-valued energy is predictable, with no completion
or path regularity needed for this measurability statement. -/
theorem PredictableField.predictable_realEnergy (h : PredictableField F H) :
    IsStronglyPredictable F (realEnergy H) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm : Measurable (fun z : ((ℝ≥0 × Ω) × ℝ) × ℝ =>
      H (min z.1.1.1 z.1.2.toNNReal) z.1.1.2 z.2) :=
    h.comp (((Picard.predictable_min F).comp (measurable_fst.fst.prodMk
      (measurable_real_toNNReal.comp measurable_fst.snd))).prodMk measurable_snd)
  have hg := (hm.pow_const 2).eNorm.lintegral_prod_right' (ν := volume)
  have hi : MeasurableSet {z : (ℝ≥0 × Ω) × ℝ | z.2 ∈ Ioc (0:ℝ) z.1.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_coe_nnreal_real.comp
        ((Picard.predictable_time (F := F)).comp measurable_fst)))
  have hu := (hg.indicator hi).lintegral_prod_right' (ν := volume)
  apply Measurable.stronglyMeasurable
  convert hu.ennreal_toReal using 1
  funext z
  apply congrArg ENNReal.toReal
  change (∫⁻ s in Ioc (0:ℝ) z.1, spatialEnergy H z.2 s) = _
  rw [← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro s
  by_cases hs : s ∈ Ioc (0:ℝ) z.1
  · have hl := Real.toNNReal_le_iff_le_coe.mpr hs.2
    simp only [Set.indicator, mem_ofPred_eq,hs,ite_true,spatialEnergy,min_eq_right hl]
  · simp only [Set.indicator, mem_ofPred_eq,hs,ite_false]

/-- The energy stops bound the actual compensator, pointwise in both variables. -/
theorem realEnergy_stopped_le (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    stoppedProcess (realEnergy H) (energyStop H n) t ω ≤ (n:ℝ) := by
  rw [← realEnergy_stopField]
  let K := stopField (energyStop H n) H
  have hb : pathEnergy K t ω ≤ (n:ℝ≥0∞) := by
    change windowEnergy K 0 t ω ≤ _
    rw [← windowEnergy_as_total]
    refine le_trans ?_ (stopped_pathEnergy_le H n ω)
    apply lintegral_mono
    intro s
    apply lintegral_mono
    intro x
    simp only [zeroExtendField,timeWindow,K]
    split_ifs <;> simp
  exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hb).trans_eq (by simp)

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    (W : WhiteNoise P F) (h : PredictableField F H) (hL : LocallySquareIntegrable P H)

/-- Characterization of the predictable bracket of the continuous local
Walsh integral through the compensated-square local martingale property. -/
theorem localIntegral_bracket :
    realEnergy H 0 = 0 ∧ IsStronglyPredictable F (realEnergy H) ∧
    (∀ᵐ ω ∂P, Monotone (fun t => realEnergy H t ω) ∧ Continuous (fun t => realEnergy H t ω) ∧
      Continuous (fun t => compensatedSquare H (localIntegral W h hL) t ω)) ∧
    Locally (fun Z => Martingale Z F P) F (compensatedSquare H (localIntegral W h hL)) P := by
  refine ⟨realEnergy_zero H,h.predictable_realEnergy,?_,
    localIntegral_compensated_localMartingale W h hL⟩
  filter_upwards [realEnergy_regular h hL] with ω hw
  exact ⟨hw.2.1,hw.2.2,(((localIntegral_spec W h hL).1.1 ω).pow 2).sub hw.2.2⟩

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem square_submartingale {X : ℝ≥0 → Ω → ℝ} (hm : Martingale X F P)
    (hx : ∀ t, MemLp (X t) 2 P) :
    Submartingale (fun t ω => X t ω ^ 2) F P := by
  have hi (t) : Integrable (fun ω => X t ω ^ 2) P :=
    (memLp_two_iff_integrable_sq (hx t).aestronglyMeasurable).mp (hx t)
  refine submartingale_of_setIntegral_le
    (fun t => ((hm.1 t).measurable.pow_const 2).stronglyMeasurable) hi ?_
  intro s t hst A hA
  have hc : Integrable (fun ω => X s ω * (X t ω - X s ω)) P :=
    (hx s).integrable_mul ((hx t).sub (hx s))
  have he := setIntegral_past_mul_increment hm hx hst hA
  have hle := integral_mono (μ := P.restrict A) ((hi s).add (hc.const_mul 2)).integrableOn
    (hi t).integrableOn (fun ω => by
      simp only [Pi.add_apply]
      nlinarith only [sq_nonneg (X t ω - X s ω)])
  simp only [Pi.add_apply] at hle
  rwa [integral_add (hi s).integrableOn (hc.const_mul _).integrableOn, integral_const_mul,
    he,mul_zero,add_zero] at hle

theorem energyStop_secondMoment (n : ℕ) (t : ℝ≥0) :
    (∫ ω, stoppedProcess (localIntegral W h hL) (energyStop H n) t ω ^ 2 ∂P) ≤ (n:ℝ) := by
  let X := stoppedProcess (localIntegral W h hL) (energyStop H n)
  let K := stopField (energyStop H n) H
  have hi := h.stopField (h.isStoppingTime_energyStop n)
  have hf := h.memLp_energyStop (P := P) n
  have he := (localIntegral_spec W h hL).1.2 n
  have hz : X 0 = 0 := by
    funext ω
    exact (stoppedProcess_eq_of_le (show (↑(0:ℝ≥0) : WithTop ℝ≥0) ≤ energyStop H n ω from
      bot_le)).trans (congrFun (localIntegral_spec W h hL).2.1 ω)
  have hs := setIntegral_sq_increment hi hf W (X := X) he (show 0 ≤ t from bot_le)
    MeasurableSet.univ
  simp only [Measure.restrict_univ,hz,realEnergy_zero,Pi.zero_apply,sub_zero,integral_zero] at hs
  refine hs.trans_le ?_
  refine (integral_mono (integrable_realEnergy hi hf t) (integrable_const (n:ℝ)) ?_).trans_eq
    (by simp)
  intro ω
  rw [realEnergy_stopField]
  exact realEnergy_stopped_le H n t ω

theorem energyStop_doob (n : ℕ) (q : ℕ → ℝ≥0) (T : ℝ≥0) (hq : ∀ i, q i ≤ T) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * P {ω | ∃ i, (ε:ℝ) ≤
      stoppedProcess (localIntegral W h hL) (energyStop H n) (q i) ω ^ 2} ≤ (n:ℝ≥0∞) := by
  have hs := localIntegral_spec W h hL
  have hx := square_submartingale (hs.2.2.2.2 n)
    (fun t => (Lp.memLp _).ae_eq (hs.1.2 n t).symm)
  refine (doob_countableGrid hx (fun _ _ => sq_nonneg _) q T hq ε).trans ?_
  simpa using ENNReal.ofReal_le_ofReal (energyStop_secondMoment W h hL n T)

/-- Weak maximal bound on a whole compact interval for the integral stopped
at energy n. The threshold is applied to the square of the integral. -/
theorem energyStop_maximal (n : ℕ) (T ε : ℝ≥0) :
    (ε : ℝ≥0∞) * P {ω | ∃ t ≤ T, (ε:ℝ) <
      stoppedProcess (localIntegral W h hL) (energyStop H n) t ω ^ 2} ≤ (n:ℝ≥0∞) := by
  let q := TopologicalSpace.denseSeq (Iic T)
  let X := stoppedProcess (localIntegral W h hL) (energyStop H n)
  refine le_trans (mul_le_mul_of_nonneg_left (measure_mono ?_) bot_le) (energyStop_doob W h hL n
    (fun i => (q i).val) T (fun i => (q i).property) ε)
  rintro ω ⟨t,ht,he⟩
  by_contra hn
  have hc := continuous_stopped_path (energyStop H n) (localIntegral_spec W h hL).1.1 ω
  have hclosed : IsClosed {r : Iic T | X r ω ^ 2 ≤ (ε:ℝ)} :=
    isClosed_le ((hc.pow 2).comp continuous_subtype_val) continuous_const
  let r : Iic T := ⟨t, ht⟩
  have hall : X r.val ω ^ 2 ≤ (ε:ℝ) :=
    (TopologicalSpace.denseRange_denseSeq (Iic T)).induction_on r hclosed
      (fun i => le_of_lt (lt_of_not_ge (fun h => hn ⟨i,h⟩)))
  exact he.not_ge hall

end SheTheorem
