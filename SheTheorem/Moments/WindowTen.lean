module
public import SheTheorem.Moments.WalshTen
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
open MeasureTheory Set Filter Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace SheTheorem.Moments

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {H : SolutionField Ω} {a T : ℝ≥0}

theorem window_eq (H : SolutionField Ω) (a T : ℝ≥0) :
    timeWindow 0 T (timeWindow a T H) = timeWindow a T H := by
  funext s ω x
  simp only [timeWindow,mem_Ioc]
  have ha : 0 ≤ a := bot_le
  split_ifs <;> first | rfl | grind

theorem window_path (H : SolutionField Ω) (a T : ℝ≥0) :
    pathEnergy (timeWindow a T H) T = windowEnergy H a T := by
  funext ω
  change windowEnergy _ 0 T _ = _
  rw [← windowEnergy_as_total,window_eq,windowEnergy_as_total]

theorem norm_moment {Y : Ω → ℝ} {n : ℕ} (hn : n ≠ 0) (hy : AEStronglyMeasurable Y P) :
    lpNorm Y n P ^ n = ∫ ω, ‖Y ω‖ ^ n ∂P := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp) hy, ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast]
  rw [← Real.rpow_mul_natCast (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _),
    inv_mul_cancel₀ (by positivity : (n : ℝ) ≠ 0),Real.rpow_one]

theorem norm_bound {Y A : Ω → ℝ} (hy : AEStronglyMeasurable Y P) (ha : MemLp A 5 P)
    (hn : ∀ ω, 0 ≤ A ω)
    (hb : (∫ ω, Y ω ^ 10 ∂P) ≤ tenConstant * ∫ ω, A ω ^ 5 ∂P) :
    lpNorm Y 10 P ^ 2 ≤ (45 * (10/9)^8) * lpNorm A 5 P := by
  apply (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg (by positivity) lpNorm_nonneg) (by decide : 5 ≠ (0:ℕ))).mp
  rw [← pow_mul, mul_pow]
  have hv := norm_moment (n := 10) (by decide) hy
  have hw := norm_moment (n := 5) (by decide) ha.aestronglyMeasurable
  simp only [Nat.cast_ofNat,Real.norm_eq_abs,Even.pow_abs (by decide : Even 10)] at hv
  simp only [Nat.cast_ofNat,Real.norm_of_nonneg (hn _)] at hw
  rw [show 2 * 5 = (10:ℕ) by decide,hv,hw,
    show (45 * (10/9:ℝ)^8)^5 = tenConstant by unfold tenConstant; ring]
  exact hb

variable [IsProbabilityMeasure P]

/-- Finiteness a.s. prevents toReal from masking infinite energy. -/
theorem window_mem (h : PredictableField F H)
    (he : ∀ᵐ ω ∂P, windowEnergy H a T ω ≠ ∞)
    (ha : MemLp (fun ω => (windowEnergy H a T ω).toReal) 5 P) :
    MemLp (zeroExtendField (timeWindow a T H)) 2 (volume.prod (P.prod volume)) := by
  have hm := (h.timeWindow a T).measurable_zeroExtend
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine ⟨(hm.pow_const 2).aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  rw [← h.windowEnergy_eq]
  have hi := ha.integrable (by norm_num)
  have hh := (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)).mp
    hi.hasFiniteIntegral
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hh
  filter_upwards [he] with ω hw
  exact (ENNReal.ofReal_toReal hw).symm

variable [F.IsRightContinuous] [F.IsComplete P]

theorem window_version (W : WhiteNoise P F) (h : PredictableField F H)
    (hm : MemLp (zeroExtendField (timeWindow a T H)) 2 (volume.prod (P.prod volume)))
    (hl : LocallySquareIntegrable P (timeWindow a T H)) :
    localIntegral W (h.timeWindow a T) hl T =ᵐ[P]
      (predictableIntegral W (h.timeWindow a T) hm : Ω → ℝ) := by
  have hp := h.timeWindow a T
  obtain ⟨Y,hy,hc⟩ := exists_continuous_integral W hp hm
  have he (s) := (hy s).trans (integralProcess_ae W hp hm s).symm
  have eq : integralUpTo W hp hm T = predictableIntegral W hp hm := by
    unfold integralUpTo predictableIntegral
    apply congrArg (closureIntegral W)
    apply Subtype.ext
    refine MemLp.toLp_congr (timeWindow_memLp hm 0 T) hm ?_
    rw [window_eq]
  rw [← eq]
  exact EventuallyEq.trans (Eventually.mono
    (localIntegral_eq_continuous_version W hp hl hm hc he) (fun _ hw => hw T)) (he T)

/-- Lemma 2.37 at p = 10, for an arbitrary half-open integration window.
Only a.s. finiteness and the fifth moment of this window's energy are used. -/
theorem walsh_window_ten (W : WhiteNoise P F) (h : PredictableField F H)
    (he : ∀ᵐ ω ∂P, windowEnergy H a T ω ≠ ∞)
    (ha : MemLp (fun ω => (windowEnergy H a T ω).toReal) 5 P) :
    let Y := (predictableIntegral W (h.timeWindow a T) (window_mem h he ha) : Ω → ℝ)
    MemLp Y 10 P ∧ lpNorm Y 10 P ^ 2 ≤
      (45 * (10/9)^8) * lpNorm (fun ω => (windowEnergy H a T ω).toReal) 5 P := by
  let hp := h.timeWindow a T
  let hm := window_mem h he ha
  let Y := (predictableIntegral W hp hm : Ω → ℝ)
  have hl : LocallySquareIntegrable P (timeWindow a T H) :=
    fun t => (ae_lt_top ((hp.measurable_pathEnergy t).mono (F.le t) le_rfl)
      (pathEnergy_finite hp hm t)).mono (fun _ hw => hw.ne)
  have hi : Integrable (fun ω => realEnergy (timeWindow a T H) T ω ^ 5) P := by
    have ha' : MemLp (fun ω => (windowEnergy H a T ω).toReal) (↑(5:ℕ)) P := by simpa
    simpa only [realEnergy,window_path,Real.norm_of_nonneg ENNReal.toReal_nonneg] using
      ha'.integrable_norm_pow'
  obtain ⟨hz,hb⟩ := localIntegral_tenth W hp hl T hi
  have hy : AEStronglyMeasurable Y P := (Lp.memLp (predictableIntegral W hp hm)).aestronglyMeasurable
  have ee : (fun ω => localIntegral W hp hl T ω ^ 10) =ᵐ[P] fun ω => Y ω ^ 10 :=
    (window_version W h hm hl).mono fun _ e => congrArg (fun x : ℝ => x^10) e
  refine ⟨?_, norm_bound hy ha (fun _ => ENNReal.toReal_nonneg) ?_⟩
  · have hh : Integrable (fun ω => ‖Y ω‖ ^ 10) P := by
      simpa only [Real.norm_eq_abs,Even.pow_abs (by decide : Even 10)] using hz.congr ee
    apply (integrable_norm_rpow_iff hy (by norm_num : (10:ℝ≥0∞) ≠ 0) (by simp)).mp
    simp only [ENNReal.toReal_ofNat]
    simpa only [Nat.cast_ofNat] using
      (show Integrable (fun ω => ‖Y ω‖ ^ (↑(10:ℕ) : ℝ)) P by simpa only [Real.rpow_natCast] using hh)
  · rw [integral_congr_ae ee] at hb
    simpa only [realEnergy,window_path] using hb

end SheTheorem.Moments
