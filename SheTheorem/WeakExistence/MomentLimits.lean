module
public import SheTheorem.WeakExistence.ResidualMoments

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw
open Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {Y : Ω → FieldPath}

open Moments
variable {b σ : Coefficient} {φ : StateMollifier} {f : CTem} {T : ℝ≥0}
    {β D : ℝ} {C : ℝ≥0}

open scoped BoundedContinuousFunction

theorem inner_rv (W : WhiteNoise P F) (A : NoiseSet) {X : Ω → ℝ} (hx : MemLp X 2 P) :
    inner ℝ (hx.toLp X) (rv W A) = ∫ ω, X ω * W.value A ω ∂P := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx.coeFn_toLp,(W.secondMoment A).1.coeFn_toLp] with ω he hw
  simp only [rv,he,hw,Real.inner_apply]

namespace Coupling
variable (c : Coupling W b σ φ f) {γ : ℝ}

/-- Convergence of the mixed test on the reconstructed space. The residual
and noise need not be independent. Both factors converge in L². -/
theorem past_mixed (h : ConditionHAt b σ γ) (hb : Measurable b) (hs : Measurable σ)
    (s T : ℝ≥0) (g : State →ᵇ ℝ) (ψ : SmoothTest) (A : NoiseSet) :
    Tendsto (fun n => ∫ u, (g (past s (c.approx n u)) * residual b f ψ T (c.path n u)) *
      (c.R n).value A u ∂sample) atTop
      (𝓝 (∫ u, (g (past s (c.limit u)) * residual b f ψ T (c.target u)) *
        c.noise.value A u ∂sample)) := by
  obtain ⟨_,d,hX,_,_⟩ := c.residual_five h hb ψ T
  let X (n : ℕ) (u : Sample) := g (past s (c.approx n u)) * residual b f ψ T (c.path n u)
  let L (u : Sample) := g (past s (c.limit u)) * residual b f ψ T (c.target u)
  obtain ⟨ha,hl,ae⟩ := c.past_weighted s g (D:=d) (X:=fun n => residual b f ψ T ∘ c.path n)
    (L:=residual b f ψ T ∘ c.target) (fun n => (hX n).2)
    ((c.test_limits h hb hs).mono fun _ hu => (hu ψ T).2.1)
  have a (n) : MemLp (X n) 2 sample := (ha n).1.mono_exponent (by norm_num)
  have l : MemLp L 2 sample := hl.mono_exponent (by norm_num)
  have conv := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' X a L l).mpr
    (tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num)
      (fun n => (a n).aestronglyMeasurable) l (ui_below_five (by norm_num) (by norm_num) ha) ae)
  simpa only [inner_rv,X,L] using conv.inner (𝕜:=ℝ) (c.noise_limit A)

theorem residual_second (h : ConditionHAt b σ γ) (hb : Measurable b) (hs : Measurable σ)
    (ψ : SmoothTest) (T : ℝ≥0) :
    Tendsto (fun n => ∫ u, residual b f ψ T (c.path n u) ^ 2 ∂sample) atTop
      (𝓝 (∫ u, residual b f ψ T (c.target u) ^ 2 ∂sample)) := by
  obtain ⟨_,_,ha,_,_⟩ := c.residual_five h hb ψ T
  have a (n) : MemLp (residual b f ψ T ∘ c.path n) 2 sample :=
    (ha n).2.1.mono_exponent (by norm_num)
  obtain ⟨l,hl,_⟩ := c.residual_L2 h hb hs ψ T
  have conv := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ a _ l).mpr hl
  have eq {X : Sample → ℝ} (hx : MemLp X 2 sample) :
      ‖hx.toLp X‖ ^ 2 = ∫ u, X u ^ 2 ∂sample := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hx.coeFn_toLp] with u hu
    simp [hu,sq]
  simpa only [eq,Function.comp_apply] using conv.norm.pow 2

theorem weak_of_tests (h : ConditionHAt b σ γ) (hb : Measurable b) (hs : Measurable σ)
    (he : ∀ ψ T, (∫ u, residual b f ψ T (c.target u) ^ 2 ∂sample) =
      ∫ u, c.finalEnergy ψ T u ∂sample)
    (hx : ∀ ψ T, Mixed c.noise (testedDiffusion σ (readPath c.target) ψ) T
      (residual b f ψ T ∘ c.target)) :
    WeakSolution c.noise b σ f (readPath c.target) :=
  c.weak_of_moments h hb hs (fun ψ T => (c.residual_L2 h hb hs ψ T).1) he hx

end Coupling
end SheTheorem.JointLaw
