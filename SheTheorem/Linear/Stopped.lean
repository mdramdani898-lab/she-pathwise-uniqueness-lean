module
public import SheTheorem.Linear.Drift

@[expose] public section
open MeasureTheory Set Filter Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear
open WeightedConvolution HilbertIntegral
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {τ : Ω → WithTop ℝ≥0} {T s t r : ℝ≥0}
    {b σ : Coefficient} {κ : PositiveExponent} {n a : ℝ}

/-- One of the two original weak solutions localized on the common stop.
No moment bound is imposed on the unstopped field. -/
structure Stopped (W : WhiteNoise P F) (b σ : Coefficient) (τ : Ω → WithTop ℝ≥0)
    (T : ℝ≥0) (κ : PositiveExponent) (n : ℝ) where
  f : CTem
  u : SolutionField Ω
  weak : WeakSolution W b σ f u
  borel : BorelCoefficients b σ
  coeff : ConditionH b σ
  stop : IsStoppingTime F τ
  horizon : ∀ᵐ ω ∂P, τ ω ≤ ↑T
  bound : ∀ᵐ ω ∂P, ∀ q ≤ T, ∀ y, temWeight κ y * |stoppedProcess u τ q ω y| ≤ n

namespace Stopped
variable (L : Stopped W b σ τ T κ n)

def U := heatContinuation τ L.u
def G := stopField τ (driftSlice b L.u)
def B := stoppedDiffusion τ σ L.u

theorem predU : PredictableField F L.U := L.weak.predictable.heatContinuation L.stop
theorem predG : PredictableField F L.G := L.weak.predictable.stoppedDiffusion L.stop L.borel.1
theorem predB : PredictableField F L.B := L.weak.predictable.stoppedDiffusion L.stop L.borel.2

theorem local_bound : ∀ᵐ ω ∂P, ∀ q ≤ T, (q : WithTop ℝ≥0) ≤ τ ω →
    ∀ y, temWeight κ y * |L.u q ω y| ≤ n := by
  filter_upwards [L.bound] with ω hw q hq hs y
  simpa only [stoppedProcess_eq_of_le hs] using hw q hq y

theorem envelope : ∃ M : ℝ, 0 ≤ M ∧ RestartEnvelope P L.G L.B T M κ.val := by
  obtain ⟨ω,hω⟩ := L.bound.exists
  have hn : 0 ≤ n := (mul_nonneg (exp_pos _).le (abs_nonneg _)).trans (hω 0 bot_le 0)
  exact stopped_envelope L.weak.predictable L.stop L.borel L.coeff κ hn L.local_bound

theorem env : RestartEnvelope P L.G L.B T L.envelope.choose κ.val :=
  L.envelope.choose_spec.2

/-- A simultaneous exponential envelope after heat continuation. This bound
is used only for finiteness, not for the sharp L¹ comparison constant. -/
theorem growth : Backward.Growth P L.U T κ := by
  let C := 2*|n| * exp (κ.val^2*T/2)
  refine ⟨C,?_⟩
  filter_upwards [L.bound,L.weak.paths] with ω hw hv q hq x
  obtain ⟨v,_,he⟩ := hv
  let d := cutTime τ q ω
  let l := q-d
  have hcut : ∀ y, temWeight κ y * |v d y| ≤ |n| := by
    intro y
    rw [← he]
    exact (hw q hq y).trans (le_abs_self _)
  have hlag : (l:ℝ) ≤ T := NNReal.coe_le_coe.mpr (tsub_le_self.trans hq)
  have hb : temWeight κ x * |heatAverage (v d) l x| ≤ C := by
    rcases (show 0 ≤ (l:ℝ) from l.property).eq_or_lt with e|e
    · rw [← e,heatAverage_zero]
      refine (hcut x).trans ?_
      have hh := one_le_exp_iff.mpr (show 0 ≤ κ.val^2*T/2 by positivity)
      unfold C
      nlinarith [abs_nonneg n]
    rw [heatAverage_eq_sub _ e]
    exact ((v d).heatKernel_bound e κ hcut x).2.trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlag (sq_nonneg _))
          (by norm_num))) (by positivity))
  unfold temWeight at hb
  rw [neg_mul,exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)] at hb
  change |heatAverage (L.u d ω) l x| ≤ _
  rw [show L.u d ω = (v d).toContinuousMap from funext (he _)]
  exact hb

theorem second : SecondBound P L.U T L.growth.choose κ.val := by
  intro q hq x
  let C := L.growth.choose * exp (κ.val*|x|)
  have hm : Measurable (fun ω => L.U q ω x) :=
    (measurable_field L.predU).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have hb : ∀ᵐ ω ∂P, L.U q ω x ^ 2 ≤ C ^ 2 := by
    filter_upwards [L.growth.choose_spec] with ω hw
    exact sq_le_sq.mpr ((hw q hq x).trans (le_abs_self _))
  have hi : Integrable (fun ω => L.U q ω x ^ 2) P :=
    (integrable_const (C^2)).mono' (hm.pow_const 2).aestronglyMeasurable
      (hb.mono fun _ h => by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨hi,(integral_mono_ae hi (integrable_const _) hb).trans_eq ?_⟩
  simp only [integral_const,probReal_univ,one_smul,C,two_mul,add_mul,exp_add,sq]
  ring

variable (ha : 0 < a) (hk : 2*κ.val < a)

/-- The fixed-time Hilbert class of the actual stopped continuation. -/
def X := L.second.state L.predU ha hk
def g := L.env.second.1.state L.predG ha hk

theorem reprX (hr : r ≤ T) : Represents (L.X ha hk r) (L.U r) := by
  have h := (L.second.state_rows L.predU ha hk r).1.agrees
  rw [min_eq_left hr] at h
  exact h

theorem reprG (hr : r ≤ T) : Represents (L.g ha hk r) (L.G r) := by
  have h := (L.env.second.1.state_rows L.predG ha hk r).1.agrees
  rw [min_eq_left hr] at h
  exact h

def trial (hs : s ≤ T) (ht : t ≤ T) : Trial P F s t a where
  field := L.U
  pred := L.predU
  state := L.X ha hk
  past := past_of_represents L.predU (L.reprX ha hk hs)
  repr := fun _ hq => L.reprX ha hk (hq.2.trans ht)
  bounded := ⟨_,fun q _ => (L.second.state_rows L.predU ha hk q).2⟩

theorem g_mem (s t : ℝ≥0) :
    MemLp (fun q : ℝ => L.g ha hk q.toNNReal) 2 (volume.restrict (Ioc (s:ℝ) (t:ℝ))) := by
  refine MemLp.of_bound ((L.env.second.1.state_measurable L.predG ha hk).comp_measurable
    measurable_real_toNNReal).aestronglyMeasurable
    (√(∫ x, majorant L.envelope.choose κ.val x ∂spatialMeasure a)) ?_
  filter_upwards [] with q
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    (Real.sqrt_le_sqrt (L.env.second.1.state_rows L.predG ha hk q.toNNReal).2)

theorem restart (hs : s ≤ r) (hr : r ≤ T) :
    L.X ha hk r = evolve P ha.le (r-s) (L.X ha hk s) + drift ha.le (L.g ha hk) s r +
      convolution W L.predB ha.le (L.env.second.2.input L.predB ha.le hk hs hr) := by
  have hm (q : ℝ≥0) (_ : q ≤ T) : LocalMildAt W L.predB L.f L.G L.U q :=
    L.weak.heatContinuation_mild L.stop L.horizon L.borel L.coeff κ L.local_bound q
  obtain ⟨X,Y,hX,hY,he⟩ := restart_of_local W L.predG L.predB L.f L.env κ.property.le hk hs hr hm
  rw [(L.reprX ha hk hr).unique hY,(L.reprX ha hk (hs.trans hr)).unique hX]
  exact he

end Stopped
end SheTheorem.Linear
