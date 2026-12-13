module
public import SheTheorem.Moments.StrongDoob
public import SheTheorem.WalshBracket
public import SheTheorem.HeatContinuation

@[expose] public section
open MeasureTheory Set Filter Real TopologicalSpace
open scoped NNReal ENNReal Topology
noncomputable section
namespace SheTheorem.Moments

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} {H : SolutionField Ω}

def firstLevel (X : ℝ≥0 → Ω → ℝ) (l : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  sInf {u | ∃ r : ℝ≥0, ↑r = u ∧ l ≤ |X r ω|}

def firstEnergy (H : SolutionField Ω) (l : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  sInf {u | ∃ r : ℝ≥0, ↑r = u ∧ (l:ℝ≥0∞) ≤ pathEnergy H r ω}

def doubleStop (X : ℝ≥0 → Ω → ℝ) (H : SolutionField Ω) (T : ℝ≥0) (l : ℕ) (ω : Ω) :=
  min (min (firstLevel X l ω) (firstEnergy H l ω)) (T : WithTop ℝ≥0)

theorem firstLevel_lt (l : ℝ) (ω : Ω) (t : ℝ≥0) :
    firstLevel X l ω < t ↔ ∃ r : ℝ≥0, r < t ∧ l ≤ |X r ω| := by
  rw [firstLevel,sInf_lt_iff]
  exact ⟨fun ⟨_,⟨r,rfl,hr⟩,ht⟩ => ⟨r,WithTop.coe_lt_coe.mp ht,hr⟩,
    fun ⟨r,ht,hr⟩ => ⟨r,⟨r,rfl,hr⟩,WithTop.coe_lt_coe.mpr ht⟩⟩

theorem firstEnergy_lt (l : ℕ) (ω : Ω) (t : ℝ≥0) :
    firstEnergy H l ω < t ↔ ∃ r : ℝ≥0, r < t ∧ (l:ℝ≥0∞) ≤ pathEnergy H r ω := by
  rw [firstEnergy,sInf_lt_iff]
  exact ⟨fun ⟨_,⟨r,rfl,hr⟩,ht⟩ => ⟨r,WithTop.coe_lt_coe.mp ht,hr⟩,
    fun ⟨r,ht,hr⟩ => ⟨r,⟨r,rfl,hr⟩,WithTop.coe_lt_coe.mpr ht⟩⟩

theorem attained (hc : ∀ ω, Continuous (fun r => X r ω)) (ω : Ω) (t : ℝ≥0) :
    ∃ r ≤ t, maximal X t ω = |X r ω| ∧ ∀ u ≤ t, |X u ω| ≤ maximal X t ω := by
  have hcomp : IsCompact (Iic t) := Icc_bot (a := t) ▸ (isCompact_Icc (a := (⊥:ℝ≥0)) (b := t))
  obtain ⟨r,hr,h⟩ := hcomp.exists_isMaxOn ⟨t,le_rfl⟩ (hc ω).abs.continuousOn
  have hh : ∀ u ≤ t, |X u ω| ≤ |X r ω| := fun _ hu => h hu
  have hl := maximal_isLUB (hc ω).continuousOn (abs_nonneg _) hh
  exact ⟨r,hr,le_antisymm (maximal_le (abs_nonneg _) hh) (hl.1 ⟨r,hr,rfl⟩),
    fun u hu => hl.1 ⟨u,hu,rfl⟩⟩

variable [F.IsRightContinuous]

theorem stopLevel (ha : StronglyAdapted F X) (hc : ∀ ω, Continuous (fun r => X r ω)) (l : ℝ) :
    IsStoppingTime F (firstLevel X l) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  let q := denseSeq ℝ≥0
  have he : {ω | firstLevel X l ω < t} =
      ⋃ i : ℕ, ⋃ (_ : q i < t), {ω | l ≤ maximal X (q i) ω} := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion,firstLevel_lt]
    constructor
    · rintro ⟨s,hst,hs⟩
      obtain ⟨_,⟨i,rfl⟩,hi,hj⟩ := (show Dense (range q) from denseRange_denseSeq _).exists_between hst
      obtain ⟨_,_,_,hh⟩ := attained hc ω (q i)
      exact ⟨i,hj,hs.trans (hh s hi.le)⟩
    · rintro ⟨i,hi,h⟩
      obtain ⟨r,hr,e,_⟩ := attained hc ω (q i)
      exact ⟨r,hr.trans_lt hi,h.trans_eq e⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro hi
  apply measurableSet_le measurable_const
  apply Measurable.iSup
  intro n
  have hs : ∀ r ∈ net (q i) n, r ≤ t := fun r hr => (net_le _ n r hr).trans hi.le
  generalize net (q i) n = S at *
  induction S using Finset.induction_on with
  | empty => exact measurable_const
  | @insert r S _ ih =>
    have hr := ((ha r).norm.mono (F.mono (hs r (by simp)))).measurable
    simpa only [show peak X (insert r S) = _ from funext (peak_insert X r S),
      Real.norm_eq_abs] using hr.max (ih (fun j hj => hs j (Finset.mem_insert_of_mem hj)))

theorem stopEnergy (h : PredictableField F H) (l : ℕ) :
    IsStoppingTime F (firstEnergy H l) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  let q := denseSeq ℝ≥0
  have he : {ω | firstEnergy H l ω < t} =
      ⋃ i : ℕ, ⋃ (_ : q i < t), {ω | (l:ℝ≥0∞) ≤ pathEnergy H (q i) ω} := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion,firstEnergy_lt]
    constructor
    · rintro ⟨s,hst,hs⟩
      obtain ⟨_,⟨i,rfl⟩,hi,hj⟩ := (show Dense (range q) from denseRange_denseSeq _).exists_between hst
      exact ⟨i,hj,hs.trans (pathEnergy_mono H ω hi.le)⟩
    · exact fun ⟨i,hi,hv⟩ => ⟨q i,hi,hv⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun hi =>
    F.mono hi.le _ (measurableSet_le measurable_const (h.measurable_pathEnergy (q i)))

theorem stop_le_energy (X : ℝ≥0 → Ω → ℝ) (H : SolutionField Ω) (T : ℝ≥0) (l : ℕ) :
    doubleStop X H T l ≤ energyStop H l := by
  intro ω
  refine (min_le_left ..).trans ((min_le_right ..).trans ?_)
  apply sInf_le_sInf
  rintro _ ⟨r,rfl,hr⟩
  exact ⟨r,rfl,hr.le⟩

theorem stopped_bound (hc : ∀ ω, Continuous (fun r => X r ω)) (h0 : X 0 = 0)
    (H : SolutionField Ω) (T : ℝ≥0) (l : ℕ) (t : ℝ≥0) (ω : Ω) :
    |stoppedProcess X (doubleStop X H T l) t ω| ≤ (l:ℝ) := by
  let u := cutTime (doubleStop X H T l) t ω
  change |X u ω| ≤ (l:ℝ)
  rcases eq_or_lt_of_le (show 0 ≤ u from bot_le) with e|e
  · simp [← e,h0]
  have hsub : Iio u ⊆ {q | |X q ω| ≤ (l:ℝ)} := by
    intro q hq
    have hh : (q:WithTop ℝ≥0) < firstLevel X l ω :=
      ((lt_cutTime_iff q).mp hq).2.trans_le ((min_le_left ..).trans (min_le_left ..))
    exact le_of_not_ge (fun h => hh.not_ge (sInf_le ⟨q,rfl,h⟩))
  apply (isClosed_le (hc ω).abs continuous_const).closure_subset (closure_mono hsub ?_)
  rw [closure_Iio' (show (Iio u).Nonempty from ⟨0,e⟩)]
  exact le_rfl

theorem stop_eventually (hc : ∀ ω, Continuous (fun r => X r ω)) (hL : LocallySquareIntegrable P H)
    (T : ℝ≥0) : ∀ᵐ ω ∂P, ∀ᶠ l : ℕ in atTop, doubleStop X H T l ω = T := by
  filter_upwards [hL T] with ω hw
  obtain ⟨i,hi⟩ := exists_nat_gt (maximal X T ω)
  obtain ⟨j,hj⟩ := ENNReal.exists_nat_gt hw
  obtain ⟨_,_,_,hh⟩ := attained hc ω T
  filter_upwards [eventually_ge_atTop i,eventually_ge_atTop j] with l hl hl'
  apply min_eq_right
  apply le_min
  · apply le_of_not_gt
    rw [firstLevel_lt]
    rintro ⟨r,hr,he⟩
    exact (hi.trans_le (Nat.cast_le.mpr hl)).not_ge (he.trans (hh r hr.le))
  · apply le_of_not_gt
    rw [firstEnergy_lt]
    rintro ⟨r,hr,he⟩
    exact (hj.trans_le (Nat.cast_le.mpr hl')).not_ge (he.trans (pathEnergy_mono H ω hr.le))

/-- The two martingales used in the expectation calculation. No higher
moment identities are included in this interface. -/
structure Pair (F : Filtration ℝ≥0 m) (P : Measure Ω) (N C : ℝ≥0 → Ω → ℝ) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  start : N 0 = 0
  zero : C 0 = 0
  mart : Martingale N F P
  square : Martingale (fun t ω => N t ω^2 - C t ω) F P
  cont : ∀ ω, Continuous (fun t => N t ω)
  bound : ∀ t ω, |N t ω| ≤ K
  energy : ∀ᵐ ω ∂P, Monotone (fun t => C t ω) ∧ Continuous (fun t => C t ω) ∧ ∀ t, C t ω ≤ K

variable [IsProbabilityMeasure P] [F.IsComplete P]
    (W : WhiteNoise P F) (h : PredictableField F H) (hL : LocallySquareIntegrable P H)

def τ (T : ℝ≥0) (l : ℕ) := doubleStop (localIntegral W h hL) H T l
def Nstop (T : ℝ≥0) (l : ℕ) := stoppedProcess (localIntegral W h hL) (τ W h hL T l)
def Cstop (T : ℝ≥0) (l : ℕ) := stoppedProcess (realEnergy H) (τ W h hL T l)

theorem isStop (T : ℝ≥0) (l : ℕ) : IsStoppingTime F (τ W h hL T l) :=
  ((stopLevel (localIntegral_spec W h hL).2.2.1 (localIntegral_spec W h hL).1.1 l).min
    (stopEnergy h l)).min_const T

theorem stop_mem (T : ℝ≥0) (l : ℕ) :
    MemLp (zeroExtendField (stopField (τ W h hL T l) H)) 2 (volume.prod (P.prod volume)) := by
  have he : stopField (τ W h hL T l) H = stopField (τ W h hL T l) (stopField (energyStop H l) H) := by
    funext t ω x
    have hh := stop_le_energy (localIntegral W h hL) H T l ω
    change τ W h hL T l ω ≤ _ at hh
    simp only [stopField]
    split_ifs <;> first | rfl | grind
  rw [he]
  exact stopField_memLp (isStop W h hL T l) (h.memLp_energyStop l)

theorem cut_mono {σ δ : Ω → WithTop ℝ≥0} {t u : ℝ≥0} {ω : Ω}
    (htu : t ≤ u) (he : σ ω ≤ δ ω) : cutTime σ t ω ≤ cutTime δ u ω :=
  WithTop.untopA_mono ((min_le_left ..).trans_lt (WithTop.coe_lt_top _)).ne
    (min_le_min (WithTop.coe_le_coe.mpr htu) he)

theorem stopped_pair (T : ℝ≥0) (l : ℕ) :
    Pair F P (Nstop W h hL T l) (Cstop W h hL T l) l := by
  have hm := stopped_localIntegral_martingales W h hL (isStop W h hL T l) (stop_mem W h hL T l)
  have hs := localIntegral_spec W h hL
  refine ⟨by positivity,?_,?_,hm.1,hm.2,continuous_stopped_path _ hs.1.1,
    stopped_bound hs.1.1 hs.2.1 H T l,?_⟩
  · funext ω
    exact (stoppedProcess_eq_of_le (show (↑(0:ℝ≥0) : WithTop ℝ≥0) ≤ τ W h hL T l ω from bot_le)).trans
      (congrFun hs.2.1 ω)
  · funext ω
    exact (stoppedProcess_eq_of_le (show (↑(0:ℝ≥0) : WithTop ℝ≥0) ≤ τ W h hL T l ω from bot_le)).trans
      (congrFun (realEnergy_zero H) ω)
  filter_upwards [realEnergy_regular h hL] with ω hw
  let σ := τ W h hL T l
  refine ⟨fun t u htu => hw.2.1 (cut_mono (σ := σ) (δ := σ) (ω := ω) htu le_rfl),
    hw.2.2.comp (continuous_cutTime σ ω),fun t => ?_⟩
  exact (hw.2.1 (cut_mono (σ := σ) (δ := energyStop H l) (ω := ω) (le_refl t)
    (stop_le_energy _ _ _ _ ω))).trans (realEnergy_stopped_le H l t ω)

theorem Cstop_le (T : ℝ≥0) (l : ℕ) :
    ∀ᵐ ω ∂P, Cstop W h hL T l T ω ≤ realEnergy H T ω := by
  filter_upwards [realEnergy_regular h hL] with ω hw
  apply hw.2.1
  exact (WithTop.untopA_le_iff ((min_le_left ..).trans_lt (WithTop.coe_lt_top _)).ne).mpr
    (min_le_left ..)

theorem Nstop_eventually (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᶠ l : ℕ in atTop, Nstop W h hL T l T ω = localIntegral W h hL T ω := by
  filter_upwards [stop_eventually (localIntegral_spec W h hL).1.1 hL T] with ω hw
  filter_upwards [hw] with l hl
  exact stoppedProcess_eq_of_le (le_of_eq hl.symm)

theorem stopped_strong_doob (T : ℝ≥0) (l : ℕ) {p : ℝ} (hp : 1 < p) :
    (∫ ω, maximal (Nstop W h hL T l) T ω ^ p ∂P) ≤
      (p/(p-1)) ^ p * ∫ ω, |Nstop W h hL T l T ω| ^ p ∂P := by
  have z := stopped_pair W h hL T l
  exact strong_doob z.mart z.nonneg (Eventually.of_forall fun ω t _ => z.bound t ω) hp

end SheTheorem.Moments
