module

public import SheTheorem.StoppedField

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 m}
variable {H : ℝ≥0 → Ω → ℝ → ℝ}

/-- Spatial square energy at real time, used only on positive time intervals. -/
def spatialEnergy (H : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : ℝ, ‖H s.toNNReal ω x ^ 2‖ₑ

/-- Accumulated energy, with infinity retained even on exceptional paths. -/
def pathEnergy (H : ℝ≥0 → Ω → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ s in Ioc (0 : ℝ) t, spatialEnergy H ω s

/-- No moment bound on the sample space is required. -/
def LocallySquareIntegrable (P : Measure Ω) (H : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  ∀ t : ℝ≥0, ∀ᵐ ω ∂P, pathEnergy H t ω ≠ ∞

theorem pathEnergy_mono (H : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) :
    Monotone (fun t => pathEnergy H t ω) :=
  fun _ _ h => lintegral_mono_set (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr h))

theorem PredictableField.measurable_pathEnergy (h : PredictableField F H) (t : ℝ≥0) :
    Measurable[F t] (pathEnergy H t) := by
  let : MeasurableSpace Ω := F t
  let c (s : ℝ) : Iic t := ⟨min s.toNNReal t, min_le_right ..⟩
  have hc : Measurable c := (measurable_real_toNNReal.min measurable_const).subtype_mk
  have hp : @Measurable ((Ω × ℝ) × ℝ) (ℝ≥0 × Ω) _ F.predictable
      (fun p => ((c p.1.2).val,p.1.1)) :=
    (measurable_inclusion_predictable (𝓕 := F) (i := t)).comp
      ((hc.comp measurable_fst.snd).prodMk measurable_fst.fst)
  have hm : Measurable (fun p : (Ω × ℝ) × ℝ => ‖H (c p.1.2) p.1.1 p.2 ^ 2‖ₑ) :=
    ((h.comp (hp.prodMk measurable_snd)).pow_const 2).eNorm
  have he : pathEnergy H t = fun ω =>
      ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ x : ℝ, ‖H (c s) ω x ^ 2‖ₑ := by
    funext ω
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hst : s.toNNReal ≤ t := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1.le]
      exact hs.2
    simp [spatialEnergy,c,min_eq_left hst]
  rw [he]
  exact (hm.lintegral_prod_right' (ν := volume)).lintegral_prod_right'

/-- First time the energy exceeds the level, with infimum of the empty set equal to infinity. -/
def energyStop (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  sInf {u | ∃ t : ℝ≥0, (t : WithTop ℝ≥0) = u ∧ (n : ℝ≥0∞) < pathEnergy H t ω}

theorem energyStop_lt_iff (n : ℕ) (ω : Ω) (t : ℝ≥0) :
    energyStop H n ω < t ↔ ∃ s : ℝ≥0, s < t ∧ (n : ℝ≥0∞) < pathEnergy H s ω := by
  rw [energyStop,sInf_lt_iff]
  exact ⟨fun ⟨_,⟨s,rfl,hs⟩,hst⟩ => ⟨s,WithTop.coe_lt_coe.mp hst,hs⟩,
    fun ⟨s,hst,hs⟩ => ⟨s,⟨s,rfl,hs⟩,WithTop.coe_lt_coe.mpr hst⟩⟩

theorem PredictableField.isStoppingTime_energyStop [F.IsRightContinuous]
    (h : PredictableField F H) (n : ℕ) : IsStoppingTime F (energyStop H n) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  let q := denseSeq ℝ≥0
  have hd : Dense (range q) := denseRange_denseSeq _
  have he : {ω | energyStop H n ω < t} =
      ⋃ i : ℕ, ⋃ (_ : q i < t), {ω | (n : ℝ≥0∞) < pathEnergy H (q i) ω} := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion,energyStop_lt_iff]
    constructor
    · rintro ⟨s,hst,hs⟩
      obtain ⟨_,⟨i,rfl⟩,hi,hj⟩ := hd.exists_between hst
      exact ⟨i,hj,hs.trans_le (pathEnergy_mono H ω hi.le)⟩
    · rintro ⟨i,hi,he⟩
      exact ⟨q i,hi,he⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun hi =>
    F.mono hi.le _ (measurableSet_lt measurable_const (h.measurable_pathEnergy (q i)))

theorem energyStop_mono (H : ℝ≥0 → Ω → ℝ → ℝ) : Monotone (energyStop H) := by
  intro i j hij ω
  apply sInf_le_sInf
  rintro _ ⟨t,rfl,ht⟩
  exact ⟨t,rfl,lt_of_le_of_lt (Nat.cast_le.mpr hij) ht⟩

theorem LocallySquareIntegrable.isLocalizingSequence [F.IsRightContinuous]
    (hL : LocallySquareIntegrable P H) (h : PredictableField F H) :
    IsLocalizingSequence F (energyStop H) P where
  isStoppingTime := h.isStoppingTime_energyStop
  mono := ae_of_all _ fun ω _ _ hle => energyStop_mono H hle ω
  tendsto_top := by
    filter_upwards [ae_all_iff.mpr fun k : ℕ => hL k] with ω hω
    refine tendsto_order.mpr ⟨?_,fun a ha => (not_top_lt ha).elim⟩
    intro a ha
    obtain ⟨t,rfl⟩ := WithTop.ne_top_iff_exists.mp ha.ne
    obtain ⟨k,hk⟩ := exists_nat_gt t
    obtain ⟨N,hN⟩ := ENNReal.exists_nat_gt (hω k)
    filter_upwards [eventually_ge_atTop N] with n hn
    apply lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hk)
    rw [← not_lt,energyStop_lt_iff]
    rintro ⟨s,hs,hns⟩
    exact hns.not_ge ((pathEnergy_mono H ω hs.le).trans
      (hN.le.trans (Nat.cast_le.mpr hn)))

/-- Increasing unions of deterministic half-open intervals exhaust the open stopped
interval. The missing endpoint is null for Lebesgue measure, including for infinite rates. -/
private theorem stopped_time_ae (u : WithTop ℝ≥0) :
    ∀ᵐ s : ℝ, 0 < s → ((s.toNNReal : WithTop ℝ≥0) ≤ u ↔ (s.toNNReal : WithTop ℝ≥0) < u) := by
  induction u using WithTop.recTopCoe with
  | top => exact ae_of_all _ fun s _ => iff_of_true le_top (WithTop.coe_lt_top _)
  | coe t =>
    have hn : ∀ᵐ s : ℝ, s ≠ (t : ℝ) := by simp [ae_iff]
    filter_upwards [hn] with s hs hpos
    rw [WithTop.coe_le_coe, WithTop.coe_lt_coe, Real.toNNReal_le_iff_le_coe,
      Real.toNNReal_lt_iff_lt_coe hpos.le]
    exact ⟨fun h => lt_of_le_of_ne h hs, le_of_lt⟩

theorem stopped_pathEnergy_le (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) (ω : Ω) :
    (∫⁻ s : ℝ, ∫⁻ x : ℝ, ‖zeroExtendField (stopField (energyStop H n) H) (s,ω,x) ^ 2‖ₑ)
      ≤ (n : ℝ≥0∞) := by
  let u := energyStop H n ω
  let q := denseSeq ℝ≥0
  have hd : Dense (range q) := denseRange_denseSeq _
  let J := {i : ℕ // (q i : WithTop ℝ≥0) < u}
  let S (i : J) := Ioc (0 : ℝ) (q i.val : ℝ)
  have hdir : Directed (· ⊆ ·) S := by
    intro i j
    rcases le_total (q i.val) (q j.val) with h|h
    · exact ⟨j,Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr h),Subset.rfl⟩
    · exact ⟨i,Subset.rfl,Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr h)⟩
  have he (s : ℝ) : s ∈ ⋃ i, S i ↔ 0 < s ∧ (s.toNNReal : WithTop ℝ≥0) < u := by
    rw [mem_iUnion]
    constructor
    · rintro ⟨i,hs,hi⟩
      exact ⟨hs,lt_of_le_of_lt (WithTop.coe_le_coe.mpr
        (Real.toNNReal_le_iff_le_coe.mpr hi)) i.property⟩
    · rintro ⟨hs,hu⟩
      have hx : ∃ a : ℝ≥0, s.toNNReal < a ∧ (a : WithTop ℝ≥0) ≤ u := by
        by_cases ht : u = ⊤
        · obtain ⟨a,ha⟩ := exists_gt s.toNNReal
          exact ⟨a,ha,ht.symm ▸ le_top⟩
        · obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp ht
          exact ⟨a,WithTop.coe_lt_coe.mp (ha.symm ▸ hu),ha.le⟩
      obtain ⟨a,ha,ha'⟩ := hx
      obtain ⟨_,⟨i,rfl⟩,hi,hj⟩ := hd.exists_between ha
      exact ⟨⟨i,(WithTop.coe_lt_coe.mpr hj).trans_le ha'⟩,
        hs,Real.toNNReal_le_iff_le_coe.mp hi.le⟩
  have hm : MeasurableSet (⋃ i, S i) := MeasurableSet.iUnion fun _ => measurableSet_Ioc
  refine le_trans (b := ∫⁻ s, (⋃ i, S i).indicator (spatialEnergy H ω) s) ?_ ?_
  · apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [stopped_time_ae u] with s hsu
    by_cases hp : 0 < s
    · have hc : (0 < s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ energyStop H n ω) ↔
          s ∈ ⋃ i, S i := by rw [he, Real.toNNReal_pos,hsu hp]
      by_cases hs : s ∈ ⋃ i, S i
      · rw [indicator_of_mem hs]
        apply lintegral_congr
        intro x
        simp only [zeroExtendField,stopField]
        split_ifs <;> first | rfl | exact absurd hp.le (by assumption) | exact absurd (hc.mpr hs) (by assumption)
      · rw [indicator_of_notMem hs]
        have hn := mt hc.mp hs
        rw [← lintegral_zero (μ := (volume : Measure ℝ))]
        apply lintegral_congr
        intro x
        simp only [zeroExtendField,stopField]
        split_ifs <;> simp
    · have hn := mt Real.toNNReal_pos.mp hp
      rw [indicator_of_notMem (mt (fun h => ((he s).mp h).1) hp)]
      simp [zeroExtendField,stopField,hn]
  · rw [lintegral_indicator hm, setLIntegral_iUnion_of_directed _ hdir]
    refine iSup_le fun i => le_of_not_gt fun hi => i.property.not_ge ?_
    exact sInf_le ⟨q i.val,rfl,hi⟩

/-- Tonelli in the coordinate order of the actual integration operator. -/
theorem PredictableField.totalEnergy_eq [SFinite P] (h : PredictableField F H) :
    (∫⁻ p, ‖zeroExtendField H p ^ 2‖ₑ ∂(volume.prod (P.prod volume))) =
      ∫⁻ ω, ∫⁻ s : ℝ, ∫⁻ x : ℝ, ‖zeroExtendField H (s,ω,x) ^ 2‖ₑ ∂volume ∂volume ∂P := by
  have hm := (h.measurable_zeroExtend.pow_const 2).eNorm
  rw [lintegral_prod _ hm.aemeasurable]
  have hu : Measurable (fun p : (ℝ × Ω) × ℝ => ‖zeroExtendField H (p.1.1,p.1.2,p.2) ^ 2‖ₑ) :=
    hm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  rw [← lintegral_lintegral_swap (f := fun (s : ℝ) (ω : Ω) =>
    ∫⁻ x : ℝ, ‖zeroExtendField H (s,ω,x) ^ 2‖ₑ)
    (hu.lintegral_prod_right' (ν := volume)).aemeasurable]
  apply lintegral_congr
  intro s
  exact lintegral_prod _ (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable

theorem PredictableField.stopped_totalEnergy_le [F.IsRightContinuous] [IsProbabilityMeasure P]
    (h : PredictableField F H) (n : ℕ) :
    (∫⁻ p, ‖zeroExtendField (SheTheorem.stopField (energyStop H n) H) p ^ 2‖ₑ
      ∂(volume.prod (P.prod volume))) ≤ (n : ℝ≥0∞) := by
  rw [(h.stopField (h.isStoppingTime_energyStop n)).totalEnergy_eq]
  exact (lintegral_mono (g := fun _ => (n : ℝ≥0∞)) (stopped_pathEnergy_le H n)).trans
    (by simp)

theorem PredictableField.memLp_energyStop [F.IsRightContinuous] [IsProbabilityMeasure P]
    (h : PredictableField F H) (n : ℕ) :
    MemLp (zeroExtendField (SheTheorem.stopField (energyStop H n) H)) 2 (volume.prod (P.prod volume)) := by
  have hm := (h.stopField (h.isStoppingTime_energyStop n)).measurable_zeroExtend
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  exact ⟨(hm.pow_const 2).aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr
    ((h.stopped_totalEnergy_le (P := P) n).trans_lt (ENNReal.natCast_lt_top n))⟩

/-- The actual sequence of continuous L² martingales on the given probability space.
No agreement between different levels is assumed. -/
theorem exists_energy_martingales [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P]
    (W : WhiteNoise P F) (h : PredictableField F H) (hL : LocallySquareIntegrable P H) :
    IsLocalizingSequence F (energyStop H) P ∧
    ∃ Y : ℕ → ℝ≥0 → Ω → ℝ, ∀ n, Martingale (Y n) F P ∧
      (∀ t, Y n t =ᵐ[P] (integralUpTo W (h.stopField (h.isStoppingTime_energyStop n))
        (h.memLp_energyStop n) t : Ω → ℝ)) ∧ (∀ ω, Continuous (fun t => Y n t ω)) := by
  refine ⟨hL.isLocalizingSequence h, ?_⟩
  choose Y hM hY hC using fun n => exists_continuous_integral_martingale W
    (h.stopField (h.isStoppingTime_energyStop n)) (h.memLp_energyStop n)
  exact ⟨Y,fun n => ⟨hM n,fun t => (hY n t).trans (integralProcess_ae W _ _ t).symm,hC n⟩⟩

end SheTheorem
