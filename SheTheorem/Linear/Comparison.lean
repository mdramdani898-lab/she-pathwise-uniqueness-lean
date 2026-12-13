module
public import SheTheorem.Linear.Stopped

@[expose] public section
open MeasureTheory Set Filter Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear
open WeightedConvolution HilbertIntegral

/-- The manuscript's truncation radius on a block of length h. -/
def radius (h : PositiveExponent) : ℝ≥0 :=
  ⟨(1/2:ℝ) * h.val ^ (-(1/4):ℝ), by have := h.property; positivity⟩

/-- Signed truncation of the ratio, using real division's value zero at zero. -/
def ratio (k : ℝ≥0) (A D : ℝ) := min (max (A/D) (-(k:ℝ))) (k:ℝ)

theorem ratio_bound (k : ℝ≥0) (A D : ℝ) : |ratio k A D| ≤ k :=
  abs_le.mpr ⟨le_min (le_max_right _ _) ((neg_nonpos.mpr k.coe_nonneg).trans k.coe_nonneg),min_le_right _ _⟩

@[simp] theorem ratio_zero (k : ℝ≥0) (A : ℝ) : ratio k A 0 = 0 := by
  simp [ratio]

theorem ratio_exact (k : ℝ≥0) {A D : ℝ} (hd : D ≠ 0) (h : |A/D| ≤ k) :
    A - ratio k A D * D = 0 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rw [ratio,max_eq_left hl,min_eq_left hu,div_mul_cancel₀ _ hd,sub_self]

theorem residual_bound (k : ℝ≥0) (A D : ℝ) : |A - ratio k A D * D| ≤ |A| := by
  by_cases hd : D = 0
  · simp [hd]
  have h : |A/D - ratio k A D| ≤ |A/D| := by
    unfold ratio
    rcases le_total 0 (A/D) with hp|hn
    · rw [max_eq_left ((neg_nonpos.mpr k.coe_nonneg).trans hp),
        abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _)),abs_of_nonneg hp]
      exact sub_le_self _ (le_min hp k.coe_nonneg)
    · rw [min_eq_left (max_le (hn.trans k.coe_nonneg) ((neg_nonpos.mpr k.coe_nonneg).trans k.coe_nonneg)),
        abs_of_nonpos (sub_nonpos.mpr (le_max_left _ _)),abs_of_nonpos hn]
      linarith [max_le hn (neg_nonpos.mpr k.coe_nonneg)]
  have hh := mul_le_mul_of_nonneg_right h (abs_nonneg D)
  rwa [← abs_mul,← abs_mul,sub_mul,div_mul_cancel₀ _ hd] at hh

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a : ℝ}

def clipped {A D : SolutionField Ω} (hA : PredictableField F A) (hD : PredictableField F D)
    (h : PositiveExponent) (s t : ℝ≥0) : Multiplier F s t where
  field q ω x := ratio (radius h) (A q ω x) (D q ω x)
  pred := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact ((Measurable.div hA hD).max measurable_const).min measurable_const
  K := radius h
  bound := fun _ _ _ _ => ratio_bound _ _ _

def subField (A B : SolutionField Ω) : SolutionField Ω := fun q ω x => A q ω x - B q ω x

theorem predSub {A B : SolutionField Ω} (ha : PredictableField F A) (hb : PredictableField F B) :
    PredictableField F (subField A B) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact Measurable.sub ha hb

namespace Stopped
variable [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}
    {τ : Ω → WithTop ℝ≥0} {T : ℝ≥0} {b σ : Coefficient} {κ : PositiveExponent} {n : ℝ}
    (L R : Stopped W b σ τ T κ n) (ha : 0 < a) (hk : 2*κ.val < a)
    (hs : s ≤ T) (ht : t ≤ T) (h : PositiveExponent)

/-- Equation (4) with the initial difference at s, the stopped drift
difference and the signed truncated diffusion ratio. -/
def comparison : Data P F s t a where
  positive := ha
  initial := L.X ha hk s - R.X ha hk s
  past := ((L.trial ha hk hs ht).diff (R.trial ha hk hs ht)).past
  forcing := subField L.G R.G
  pred := predSub L.predG R.predG
  rows q := L.g ha hk q - R.g ha hk q
  repr := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    have hqt := Real.toNNReal_le_iff_le_coe.mpr (hq.2.trans (show (t:ℝ) ≤ T from ht))
    filter_upwards [L.reprG ha hk hqt,R.reprG ha hk hqt,
      Lp.coeFn_sub (L.g ha hk q.toNNReal) (R.g ha hk q.toNNReal)] with ω hl hr he
    rw [he,Pi.sub_apply]
    exact (Lp.coeFn_sub _ _).trans (hl.sub hr)
  energy := (L.g_mem ha hk s t).sub (R.g_mem ha hk s t)
  β := clipped (predSub L.predB R.predB) (predSub L.predU R.predU) h s t

theorem drift_sub (s r : ℝ≥0) :
    drift ha.le (fun q => L.g ha hk q - R.g ha hk q) s r =
      drift ha.le (L.g ha hk) s r - drift ha.le (R.g ha hk) s r := by
  unfold drift g
  rw [← integral_sub (L.env.second.1.drift_integrable L.predG ha hk s r)
    (R.env.second.1.drift_integrable R.predG ha hk s r)]
  apply integral_congr_ae
  filter_upwards [] with q
  exact map_sub (evolve P ha.le (r-q.toNNReal)) _ _

end Stopped

/-- Subtraction in the closed Hilbert domain of the Walsh integral.
The resulting kernel has finite energy in the actual product measure. -/
theorem sub_rows {J K : Kernel P F a} {A B : SolutionField Ω}
    (hj : Rows (heatRows A s r) J.val) (hk : Rows (heatRows B s r) K.val) :
    Rows (heatRows (subField A B) s r) (J-K).val := by
  have he : heatRows (subField A B) s r =
      fun z x => heatRows A s r z x - heatRows B s r z x := by
    funext z x
    simp only [heatRows_eq,zeroExtendField,subField]
    split <;> ring
  rw [he]
  change Rows _ (J.val-K.val)
  refine ⟨hj.square.sub hk.square,?_⟩
  filter_upwards [hj.agrees,hk.agrees,Lp.coeFn_sub J.val K.val] with z h₁ h₂ hz
  rw [hz,Pi.sub_apply]
  exact (Lp.coeFn_sub _ _).trans (h₁.sub h₂)

/-- Identification of a Walsh integral by its actual kernel, including
the domain proof and the two levels of almost-everywhere agreement. -/
def WalshAt (W : WhiteNoise P F) (B : SolutionField Ω) (s r : ℝ≥0) (X : State P a) :=
  ∃ J : Kernel P F a, Rows (heatRows B s r) J.val ∧ X = walsh W a J

namespace Stopped
variable [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}
    {τ : Ω → WithTop ℝ≥0} {T : ℝ≥0} {b σ : Coefficient} {κ : PositiveExponent} {n : ℝ}
    (L R : Stopped W b σ τ T κ n) (ha : 0 < a) (hk : 2*κ.val < a)
    (hs : s ≤ T) (ht : t ≤ T) (h : PositiveExponent)

def residual : SolutionField Ω := fun q ω x =>
  let A := L.B q ω x - R.B q ω x
  let D := L.U q ω x - R.U q ω x
  A - ratio (radius h) A D * D

def errorInput (Z : Trial P F s t a) : SolutionField Ω := fun q ω x =>
  let A := L.B q ω x - R.B q ω x
  let D := L.U q ω x - R.U q ω x
  ratio (radius h) A D * (D - Z.field q ω x) + L.residual R h q ω x

theorem errorInput_eq (Z : Trial P F s t a) :
    L.errorInput R h Z = subField (subField L.B R.B)
      ((clipped (predSub L.predB R.predB) (predSub L.predU R.predU) h s t).mul Z) := by
  funext q ω x
  simp only [errorInput,residual,subField,Multiplier.mul,clipped]
  ring

theorem pred_errorInput (Z : Trial P F s t a) : PredictableField F (L.errorInput R h Z) := by
  rw [L.errorInput_eq R h Z]
  exact predSub (predSub L.predB R.predB) (Multiplier.predictable _ Z)

/-- Cancellation for an arbitrary Picard input. In particular the
identity at the left endpoint uses the same restarted initial state. -/
theorem step_error (Z : Trial P F s t a) (hr : r ∈ Icc s t) :
    WalshAt W (L.errorInput R h Z) s r
      (L.X ha hk r - R.X ha hk r - step W (L.comparison R ha hk hs ht h) Z hr) := by
  let β := (L.comparison R ha hk hs ht h).β
  have hrT := hr.2.trans ht
  let J (V : Stopped W b σ τ T κ n) :=
    heatInput W V.predB ha.le (V.env.second.2.input V.predB ha.le hk hr.1 hrT)
  have hj (V) : Rows (heatRows V.B s r) (J V).val :=
    heatInput_rows W V.predB ha.le (V.env.second.2.input V.predB ha.le hk hr.1 hrT)
  let K := heatInput W (β.predictable Z) ha.le (β.finite Z ha hr)
  have hK : Rows (heatRows (β.mul Z) s r) K.val :=
    heatInput_rows W (β.predictable Z) ha.le (β.finite Z ha hr)
  refine ⟨J L - J R - K,?_,?_⟩
  · rw [L.errorInput_eq R h Z]
    exact sub_rows (sub_rows (hj L) (hj R)) hK
  rw [L.restart ha hk hr.1 hrT,R.restart ha hk hr.1 hrT,step]
  change (_ + walsh W a (J L)) - (_ + walsh W a (J R)) -
    (evolve P ha.le (r-s) (L.X ha hk s-R.X ha hk s) +
      drift ha.le (fun q => L.g ha hk q - R.g ha hk q) s r + walsh W a K) = _
  rw [map_sub, L.drift_sub R ha hk, map_sub, map_sub]
  abel

/-- Equation (21) for any solution of (4) with the actual comparison data. -/
theorem comparison_error {Z : Trial P F s t a}
    (hz : Solves W (L.comparison R ha hk hs ht h) Z) (hr : r ∈ Icc s t) :
    WalshAt W (L.errorInput R h Z) s r (L.X ha hk r - R.X ha hk r - Z.state r) := by
  rw [(hz r hr).2]
  exact L.step_error R ha hk hs ht h Z hr

end Stopped
end SheTheorem.Linear
