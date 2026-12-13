module

/- Adapted from the event restriction and stopping arguments of
SBM/WalshMartingale.lean and SBM/WalshStoppedProcess.lean in
https://github.com/zhenyao-sun/SBM-Nonuniqueness-Lean/tree/6ba7a902bfa220028bbb2840abdd04bd0e100e81

MIT License

Copyright (c) 2026 Zhenyao_Sun

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
public import SheTheorem.IntegralLocality
public import SheTheorem.StoppingApproximation

@[expose] public section
open MeasureTheory Filter Set Topology TopologicalSpace
open scoped NNReal
noncomputable section
namespace SheTheorem

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0}
variable {H : ℝ≥0 → Ω → ℝ → ℝ} (W : WhiteNoise P F)
variable (h : PredictableField F H)
variable (hf : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume)))
variable {Y Z : ℝ≥0 → Ω → ℝ}

private theorem window_eq_of_min_eq {σ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    (hσ : IsStoppingTime F σ) (t : ℝ≥0)
    (he : ∀ ω, min (t : WithTop ℝ≥0) (τ ω) = min (t : WithTop ℝ≥0) (σ ω)) :
    integralUpTo W (h.stopField hτ) (stopField_memLp hτ hf) t =
    integralUpTo W (h.stopField hσ) (stopField_memLp hσ hf) t := by
  rw [integralUpTo_stopField W h hf hτ,integralUpTo_stopField W h hf hσ]
  congr 1
  have hs : (fun ω => min (τ ω) ↑t) = fun ω => min (σ ω) ↑t :=
    funext fun ω => (min_comm ..).trans ((he ω).trans (min_comm ..))
  rw [hs]

/-- On the finite upper approximations, each newly inspected time q stops the old
process at q on the past event {τ ≤ q}, and leaves it unchanged off that event. -/
theorem integralUpTo_upperStop_ae (hτ : IsStoppingTime F τ)
    (hY : ∀ t, Y t =ᵐ[P] (integralUpTo W h hf t : Ω → ℝ)) (n : ℕ) (t : ℝ≥0) :
    (integralUpTo W (h.stopField (upperStop_isStoppingTime hτ n))
      (stopField_memLp (upperStop_isStoppingTime hτ n) hf) t : Ω → ℝ) =ᵐ[P]
        stoppedProcess Y (upperStop τ n) t := by
  induction n generalizing t with
  | zero =>
    have he : integralUpTo W (h.stopField (upperStop_isStoppingTime hτ 0))
        (stopField_memLp (upperStop_isStoppingTime hτ 0) hf) t = integralUpTo W h hf t := by
      rw [integralUpTo_stopField W h hf (upperStop_isStoppingTime hτ 0)]
      refine Eq.trans ?_ (predictableIntegral_stopField_const W h hf t)
      congr 1
    rw [he,upperStop,stoppedProcess_const_top]
    exact (hY t).symm
  | succ n ih =>
    let q := denseSeq ℝ≥0 n
    let A := {ω | τ ω ≤ (q : WithTop ℝ≥0)}
    have hA : MeasurableSet[F q] A := hτ q
    let h₀ := upperStop_isStoppingTime hτ n
    let h₁ := upperStop_isStoppingTime hτ (n+1)
    have hmin (s : ℝ≥0) (hs : s ≤ q) (ω : Ω) :
        min (s : WithTop ℝ≥0) (upperStop τ (n+1) ω) =
          min (s : WithTop ℝ≥0) (upperStop τ n ω) := by
      rw [upperStop]
      dsimp only
      rw [← min_assoc, min_eq_left]
      exact (min_le_left ..).trans (by split; exact WithTop.coe_le_coe.mpr hs; exact le_top)
    rcases le_total t q with ht|ht
    · rw [window_eq_of_min_eq W h hf h₁ h₀ t (hmin t ht)]
      filter_upwards [ih t] with ω hω
      simpa only [stoppedProcess,hmin t ht ω] using hω
    have hq := window_eq_of_min_eq W h hf h₁ h₀ q (hmin q le_rfl)
    have hz := integralUpTo_sub_zero_event W (h.stopField h₁) (stopField_memLp h₁ hf) ht hA
      (by
        intro ω ha u hu x
        have hu' : upperStop τ (n+1) ω < (u : WithTop ℝ≥0) := by
          rw [upperStop]
          dsimp only
          apply lt_of_le_of_lt (min_le_right ..)
          split
          · exact WithTop.coe_lt_coe.mpr hu.1
          · exact absurd ha (by assumption)
        unfold stopField
        split
        · exact (hu'.not_ge (by exact (by assumption : 0 < u ∧ ↑u ≤ upperStop τ (n+1) ω).2)).elim
        · rfl)
    have he (ω : Ω) (ha : ω ∉ A) : upperStop τ (n+1) ω = upperStop τ n ω := by
      rw [upperStop]
      dsimp only
      split
      · exact absurd (by assumption) ha
      · exact min_eq_left le_top
    have hc := integralUpTo_sub_congr_event W (h.stopField h₁) (stopField_memLp h₁ hf)
      (h.stopField h₀) (stopField_memLp h₀ hf) ht hA.compl (by
        intro ω ha u _ x
        unfold stopField
        rw [he ω ha])
    rw [hq] at hz hc
    filter_upwards [hz,hc,ih t,ih q] with ω hzero hagree hIt hIq
    by_cases ha : ω ∈ A
    · refine (hzero ha).trans (hIq.trans ?_)
      have hm : min (t : WithTop ℝ≥0) (upperStop τ (n+1) ω) =
          min (q : WithTop ℝ≥0) (upperStop τ n ω) := by
        rw [upperStop]
        dsimp only
        split
        · rw [min_comm (upperStop τ n ω),← min_assoc,min_eq_right (WithTop.coe_le_coe.mpr ht)]
        · exact absurd ha (by assumption)
      simp only [stoppedProcess,hm]
    · refine (sub_left_inj.mp (hagree ha)).trans (hIt.trans ?_)
      simp only [stoppedProcess,he ω ha]

/-- Fixed-time stopping identity on the original sample space. The stop can be infinite. -/
theorem integralUpTo_stopped_ae (hτ : IsStoppingTime F τ)
    (hY : ∀ t, Y t =ᵐ[P] (integralUpTo W h hf t : Ω → ℝ))
    (hc : ∀ ω, Continuous (fun t => Y t ω)) (t : ℝ≥0) :
    (integralUpTo W (h.stopField hτ) (stopField_memLp hτ hf) t : Ω → ℝ) =ᵐ[P]
      stoppedProcess Y τ t := by
  obtain ⟨j,hj,hl⟩ := (tendstoInMeasure_of_tendsto_Lp
    (integralUpTo_upperStop_tendsto W h hf hτ t)).exists_seq_tendsto_ae
  filter_upwards [hl,ae_all_iff.mpr fun n => integralUpTo_upperStop_ae W h hf hτ hY (j n) t]
    with ω hω he
  have ht : Tendsto (fun i => min (t : WithTop ℝ≥0) (upperStop τ (j i) ω)) atTop
      (𝓝 (min (t : WithTop ℝ≥0) (τ ω))) :=
    tendsto_const_nhds.min ((upperStop_tendsto τ ω).comp hj.tendsto_atTop)
  have hn : min (t : WithTop ℝ≥0) (τ ω) ≠ ⊤ :=
    ((min_le_left ..).trans_lt (WithTop.coe_lt_top t)).ne
  exact tendsto_nhds_unique (hω.congr he)
    ((hc ω).continuousAt.tendsto.comp ((WithTop.tendsto_untopA hn).comp ht))

theorem continuous_stopped_path (τ : Ω → WithTop ℝ≥0)
    (hc : ∀ ω, Continuous (fun t => Y t ω)) (ω : Ω) :
    Continuous (fun t => stoppedProcess Y τ t ω) := by
  apply (hc ω).comp
  apply continuous_iff_continuousAt.mpr
  intro t
  have hn : min (t : WithTop ℝ≥0) (τ ω) ≠ ⊤ :=
    ((min_le_left ..).trans_lt (WithTop.coe_lt_top t)).ne
  exact (WithTop.tendsto_untopA hn).comp
    (WithTop.continuous_coe.continuousAt.tendsto.min tendsto_const_nhds)

/-- The continuous version of the truncated integral and the stopped continuous
integral are indistinguishable, without requiring completion or right continuity. -/
theorem integral_stopped_indistinguishable (hτ : IsStoppingTime F τ)
    (hY : ∀ t, Y t =ᵐ[P] (integralUpTo W h hf t : Ω → ℝ))
    (hc : ∀ ω, Continuous (fun t => Y t ω))
    (hZ : ∀ t, Z t =ᵐ[P] (integralUpTo W (h.stopField hτ) (stopField_memLp hτ hf) t : Ω → ℝ))
    (hd : ∀ ω, Continuous (fun t => Z t ω)) :
    ∀ᵐ ω ∂P, ∀ t, Z t ω = stoppedProcess Y τ t ω := by
  have he (t) := (hZ t).trans (integralUpTo_stopped_ae W h hf hτ hY hc t)
  filter_upwards [ae_all_iff.mpr fun n => he (denseSeq ℝ≥0 n)] with ω hω
  exact congrFun ((denseRange_denseSeq ℝ≥0).equalizer (hd ω) (continuous_stopped_path τ hc ω)
    (funext hω))

end SheTheorem
