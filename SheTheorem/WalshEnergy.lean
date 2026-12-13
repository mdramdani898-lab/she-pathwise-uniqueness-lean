module

/- Adapted from the conditional expectation argument in SBM/WalshEnergy.lean and
SBM/WalshMartingale.lean in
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
public import SheTheorem.WalshWindowEnergy

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t : ℝ≥0} {A : Set Ω}
    {H : ℝ≥0 → Ω → ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- The L² martingale cross term vanishes on each event known at time s. -/
theorem setIntegral_past_mul_increment (hm : Martingale X F P)
    (hx : ∀ u, MemLp (X u) 2 P) (hst : s ≤ t) (hA : MeasurableSet[F s] A) :
    (∫ ω in A, X s ω * (X t ω - X s ω) ∂P) = 0 := by
  have hd := (hx t).sub (hx s)
  have hi := (hx s).integrable_mul hd
  have he : P[X t - X s | F s] =ᵐ[P] 0 := by
    refine (condExp_sub (hm.integrable t) (hm.integrable s) _).trans ?_
    filter_upwards [hm.2 s t hst, hm.2 s s le_rfl] with ω ht hs
    simp only [Pi.sub_apply,ht,hs,sub_self,Pi.zero_apply]
  have hpull := condExp_mul_of_stronglyMeasurable_left (hm.1 s) hi (hd.integrable (by norm_num))
  have hz : P[X s * (X t - X s) | F s] =ᵐ[P] 0 := by
    filter_upwards [hpull,he] with ω hω e
    simp only [hω,Pi.mul_apply,e,Pi.zero_apply,mul_zero]
  change (∫ ω in A, (X s * (X t - X s)) ω ∂P) = 0
  rw [← setIntegral_condExp (F.le s) hi hA, integral_congr_ae (ae_restrict_of_ae hz)]
  simp

def compensatedSquare (H : ℝ≥0 → Ω → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) := X t ω ^ 2 - realEnergy H t ω

variable (W : WhiteNoise P F) (h : PredictableField F H)
    (hf : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume)))

/-- The compensated square is a martingale for every martingale version
of the integral. No fourth moment or bound on the integrand is needed. -/
theorem compensatedSquare_martingale (hm : Martingale X F P)
    (he : ∀ u, X u =ᵐ[P] (integralUpTo W h hf u : Ω → ℝ)) :
    Martingale (compensatedSquare H X) F P := by
  have hx (u) : MemLp (X u) 2 P := (Lp.memLp _).ae_eq (he u).symm
  have hi (u) : Integrable (fun ω => X u ω ^ 2) P :=
    (memLp_two_iff_integrable_sq (hx u).aestronglyMeasurable).mp (hx u)
  have hE := integrable_realEnergy h hf
  have hc (u) : Integrable (compensatedSquare H X u) P := (hi u).sub (hE u)
  have ha : StronglyAdapted F (compensatedSquare H X) := by
    intro u
    exact ((hm.1 u).measurable.pow_const 2 |>.sub (h.measurable_realEnergy u)).stronglyMeasurable
  refine ⟨ha,fun s t hst => ?_⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hc t)
    (fun _ _ _ => (hc s).integrableOn) ?_ (ha s).aestronglyMeasurable
  intro A hA _
  have hinc := setIntegral_sq_increment h hf W he hst hA
  have hz := setIntegral_past_mul_increment hm hx hst hA
  have hd := (hx t).sub (hx s)
  have hiD : Integrable (fun ω => (X t ω - X s ω)^2) P :=
    (memLp_two_iff_integrable_sq hd.aestronglyMeasurable).mp hd
  have hiM : Integrable (fun ω => X s ω * (X t ω - X s ω)) P := (hx s).integrable_mul hd
  have heq : (fun ω => X t ω^2 - X s ω^2) =
      (fun ω => (X t ω - X s ω)^2 + 2 * (X s ω * (X t ω - X s ω))) := by
    funext ω; ring
  have hdiff := congrArg (fun f : Ω → ℝ => ∫ ω in A, f ω ∂P) heq
  rw [integral_sub (hi t).integrableOn (hi s).integrableOn,
    integral_add hiD.integrableOn (hiM.const_mul _).integrableOn,integral_const_mul,hz,hinc] at hdiff
  unfold compensatedSquare
  rw [integral_sub (hi s).integrableOn (hE s).integrableOn,
    integral_sub (hi t).integrableOn (hE t).integrableOn]
  linarith only [hdiff]

theorem integralProcess_compensated_martingale :
    Martingale (compensatedSquare H (integralProcess W h hf)) F P :=
  compensatedSquare_martingale W h hf (integralProcess_martingale W h hf)
    (fun u => (integralProcess_ae W h hf u).symm)

theorem exists_continuous_compensated [F.IsComplete P] :
    ∃ Y : ℝ≥0 → Ω → ℝ, Martingale Y F P ∧
      (∀ t, Y t =ᵐ[P] (integralUpTo W h hf t : Ω → ℝ)) ∧
      (∀ ω, Continuous (fun t => Y t ω)) ∧ Martingale (compensatedSquare H Y) F P := by
  obtain ⟨Y,hm,he,hc⟩ := exists_continuous_integral_martingale W h hf
  have hy (t) := (he t).trans (integralProcess_ae W h hf t).symm
  exact ⟨Y,hm,hy,hc,compensatedSquare_martingale W h hf hm hy⟩

end SheTheorem
