module
public import SheTheorem.Moments.TaylorLimit

@[expose] public section
open MeasureTheory Set Filter Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace SheTheorem.Moments

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {N C : ℝ≥0 → Ω → ℝ} {K : ℝ}

def tenConstant : ℝ := 45^5 * (10/9)^40
theorem tenConstant_pos : 0 < tenConstant := by unfold tenConstant; positivity

theorem power10_nn (x : ℝ) : 0 ≤ x^10 := Even.pow_nonneg (by decide) _

theorem absorb {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hi : a ≤ 45 * (b ^ (1/(5/4:ℝ)) * c ^ (1/(5:ℝ))))
    (hd : b ≤ (10/9)^10 * a) : a ≤ tenConstant * c := by
  rcases ha.eq_or_lt with e|hp
  · exact e.symm.le.trans (mul_nonneg tenConstant_pos.le hc)
  have he := pow_le_pow_left₀ ha hi 5
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hb,← Real.rpow_mul_natCast hc,
    show 1/(5/4:ℝ) * ↑(5:ℕ) = ↑(4:ℕ) by norm_num,Real.rpow_natCast,
    show 1/(5:ℝ) * ↑(5:ℕ) = 1 by norm_num,Real.rpow_one] at he
  apply (mul_le_mul_iff_right₀ (pow_pos hp 4)).mp
  calc
    _ = a^5 := by ring
    _ ≤ 45^5 * (b^4 * c) := he
    _ ≤ 45^5 * (((10/9)^10 * a)^4 * c) := by gcongr
    _ = _ := by unfold tenConstant; ring

namespace Pair
variable (h : Pair F P N C K)
include h

theorem doob10 (T : ℝ≥0) :
    (∫ ω, maximal N T ω ^ 10 ∂P) ≤ (10/9)^10 * (∫ ω, N T ω ^ 10 ∂P) := by
  have hh := strong_doob (T := T) h.mart h.nonneg
    (Eventually.of_forall fun ω t _ => h.bound t ω) (p := ((10:ℕ):ℝ)) (by norm_num)
  rw [show (((10:ℕ):ℝ) / (↑(10:ℕ) - 1)) = 10/9 by norm_num] at hh
  simpa only [Real.rpow_natCast,Even.pow_abs (by decide : Even 10)] using hh

/-- The bounded-martingale estimate of Lemma 2.47 at p = 10. -/
theorem ito10_holder (T : ℝ≥0) :
    (∫ ω, N T ω ^ 10 ∂P) ≤ 45 * ((∫ ω, maximal N T ω ^ 10 ∂P) ^ (1/(5/4:ℝ)) *
      (∫ ω, C T ω ^ 5 ∂P) ^ (1/(5:ℝ))) := by
  have hm (ω) : 0 ≤ maximal N T ω := by
    obtain ⟨_,_,e,_⟩ := attained h.cont ω T
    rw [e]; exact abs_nonneg _
  have hn : 0 ≤ᵐ[P] (fun ω => maximal N T ω ^ 8) :=
    Eventually.of_forall fun ω => pow_nonneg (hm ω) _
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg
    (p := 5/4) (q := (↑(5:ℕ))) (by rw [Real.holderConjugate_iff]; norm_num)
    hn (h.cpos T) (MemLp.mono_exponent ((h.bm T).pow 8) le_top)
    (MemLp.mono_exponent (h.bc T) le_top)
  have e (ω) : (maximal N T ω ^ 8) ^ (5/4:ℝ) = maximal N T ω ^ 10 := by
    rw [← Real.rpow_natCast_mul (hm ω),show (↑(8:ℕ) * (5/4:ℝ)) = ↑(10:ℕ) by norm_num,
      Real.rpow_natCast]
  simp only [e,Real.rpow_natCast] at hh
  simp only [Nat.cast_ofNat] at hh
  exact (h.ito10_le T).trans (mul_le_mul_of_nonneg_left hh (by norm_num))

theorem moment10 (T : ℝ≥0) :
    (∫ ω, N T ω ^ 10 ∂P) ≤ tenConstant * (∫ ω, C T ω ^ 5 ∂P) := by
  have hc : 0 ≤ ∫ ω, C T ω ^ 5 ∂P :=
    integral_nonneg_of_ae ((h.cpos T).mono fun ω ho => pow_nonneg ho _)
  exact absorb (integral_nonneg fun _ => power10_nn _)
    (integral_nonneg fun _ => power10_nn _) hc
    (h.ito10_holder T) (h.doob10 T)
end Pair

omit [IsProbabilityMeasure P] in
/-- Fatou in a form retaining Bochner integrability of the limiting payoff. -/
theorem fatou10 {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hx : ∀ l, Measurable (X l)) (hy : Measurable Y)
    (hev : ∀ᵐ ω ∂P, ∀ᶠ l in atTop, X l ω = Y ω)
    (hi : ∀ l, Integrable (fun ω => X l ω ^ 10) P)
    (hK : 0 ≤ K) (hb : ∀ l, (∫ ω, X l ω ^ 10 ∂P) ≤ K) :
    Integrable (fun ω => Y ω ^ 10) P ∧ (∫ ω, Y ω ^ 10 ∂P) ≤ K := by
  let A (l : ℕ) (ω : Ω) := ENNReal.ofReal (X l ω ^ 10)
  have he : (fun ω => ENNReal.ofReal (Y ω ^ 10)) =ᵐ[P]
      fun ω => liminf (fun l => A l ω) atTop := by
    filter_upwards [hev] with ω hw
    symm
    apply Tendsto.liminf_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [hw] with l hl
    simp only [A,hl]
  have hl : (∫⁻ ω, ENNReal.ofReal (Y ω ^ 10) ∂P) ≤ ENNReal.ofReal K := by
    rw [lintegral_congr_ae he]
    refine (lintegral_liminf_le (f := A) (fun l => ((hx l).pow_const _).ennreal_ofReal)).trans ?_
    refine liminf_le_of_le (h := ?_)
    intro b h
    obtain ⟨l,hb'⟩ := h.exists
    apply hb'.trans
    exact (ofReal_integral_eq_lintegral_ofReal (hi l)
      (Eventually.of_forall fun _ => power10_nn _)).symm.le.trans (ENNReal.ofReal_le_ofReal (hb l))
  have hn : 0 ≤ᵐ[P] (fun ω => Y ω ^ 10) := Eventually.of_forall fun _ => power10_nn _
  have hi' : Integrable (fun ω => Y ω ^ 10) P :=
    ⟨(hy.pow_const _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hn).mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hi',(ENNReal.ofReal_le_ofReal_iff hK).mp
    ((ofReal_integral_eq_lintegral_ofReal hi' hn).le.trans hl)⟩

variable [F.IsRightContinuous] [F.IsComplete P] {H : SolutionField Ω}
    (W : WhiteNoise P F) (h : PredictableField F H) (hL : LocallySquareIntegrable P H)

/-- The moment constant is independent of the common stopping level. -/
theorem stopped_tenth (T : ℝ≥0) (l : ℕ)
    (hc : Integrable (fun ω => realEnergy H T ω ^ 5) P) :
    (∫ ω, Nstop W h hL T l T ω ^ 10 ∂P) ≤
      tenConstant * ∫ ω, realEnergy H T ω ^ 5 ∂P := by
  have z := stopped_pair W h hL T l
  refine (z.moment10 T).trans (mul_le_mul_of_nonneg_left
    (integral_mono_ae ((z.bc T).pow 5).int hc ?_) tenConstant_pos.le)
  filter_upwards [z.cpos T,Cstop_le W h hL T l] with ω ho he
  exact pow_le_pow_left₀ ho he _

/-- Tenth moment of the actual continuous local Walsh integral. The fifth
moment hypothesis concerns only the energy up to T, not a global L² norm. -/
theorem localIntegral_tenth (T : ℝ≥0)
    (hc : Integrable (fun ω => realEnergy H T ω ^ 5) P) :
    Integrable (fun ω => localIntegral W h hL T ω ^ 10) P ∧
    (∫ ω, localIntegral W h hL T ω ^ 10 ∂P) ≤
      tenConstant * ∫ ω, realEnergy H T ω ^ 5 ∂P := by
  have hm := (localIntegral_spec W h hL).2.2.1
  have hp : 0 ≤ ∫ ω, realEnergy H T ω ^ 5 ∂P :=
    integral_nonneg fun _ => pow_nonneg ENNReal.toReal_nonneg _
  apply fatou10 (X := fun l => Nstop W h hL T l T)
    (fun l => ((stopped_pair W h hL T l).mart.1 T).measurable.mono (F.le T) le_rfl)
    ((hm T).measurable.mono (F.le T) le_rfl) (Nstop_eventually W h hL T)
    (fun l => (((stopped_pair W h hL T l).bn T).pow 10).int)
    (mul_nonneg tenConstant_pos.le hp)
  exact fun l => stopped_tenth W h hL T l hc

end SheTheorem.Moments
