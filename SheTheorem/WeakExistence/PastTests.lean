module
public import SheTheorem.WeakExistence.CrossVitali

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
namespace Coupling
variable (c : Coupling W b σ φ f) {γ : ℝ}

/-- Bounded continuous tests of the whole stopped pair, not just the noise. -/
theorem past_weighted (s : ℝ≥0) (g : State →ᵇ ℝ)
    {X : ℕ → Sample → ℝ} {L : Sample → ℝ}
    (hx : ∀ n, MemLp (X n) 5 sample ∧ lpNorm (X n) 5 sample ≤ D)
    (ht : ∀ᵐ u ∂sample, Tendsto (fun n => X n u) atTop (𝓝 (L u))) :
    let A := fun n u => g (past s (c.approx n u)) * X n u
    let B := fun u => g (past s (c.limit u)) * L u
    (∀ n, MemLp (A n) 5 sample ∧ lpNorm (A n) 5 sample ≤ ‖g‖ * D) ∧
      MemLp B 5 sample ∧ ∀ᵐ u ∂sample, Tendsto (fun n => A n u) atTop (𝓝 (B u)) := by
  let A (n : ℕ) (u : Sample) := g (past s (c.approx n u)) * X n u
  let B (u : Sample) := g (past s (c.limit u)) * L u
  have ha (n) : MemLp (A n) 5 sample ∧ lpNorm (A n) 5 sample ≤ ‖g‖ * D := by
    have hm := ((g.continuous.comp (continuous_past s)).measurable.comp (c.ma n))
    have mx := (hx n).1
    have hc := mx.norm.const_mul ‖g‖
    have hb (u) : ‖A n u‖ ≤ ‖g‖ * ‖X n u‖ := by
      unfold A; rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm _) (norm_nonneg _)
    refine ⟨hc.mono' (hm.aestronglyMeasurable.mul mx.aestronglyMeasurable) (ae_of_all _ hb),
      (lpNorm_mono_real hc hb).trans ?_⟩
    rw [norm_scale,abs_of_nonneg (norm_nonneg _),← toReal_eLpNorm,
      eLpNorm_norm _ mx.aestronglyMeasurable,toReal_eLpNorm]
    exact mul_le_mul_of_nonneg_left (hx n).2 (norm_nonneg _)
  have ae : ∀ᵐ u ∂sample, Tendsto (fun n => A n u) atTop (𝓝 (B u)) :=
    (c.conv.and ht).mono fun _ he =>
      (((g.continuous.comp (continuous_past s)).tendsto _).comp he.1).mul he.2
  have hb := closed_bound (tendstoInMeasure_of_tendsto_ae (fun n => (ha n).1.aestronglyMeasurable) ae) ha
  exact ⟨ha,hb.1,ae⟩

theorem past_expectation (s : ℝ≥0) (g : State →ᵇ ℝ)
    {X : ℕ → Sample → ℝ} {L : Sample → ℝ}
    (hx : ∀ n, MemLp (X n) 5 sample ∧ lpNorm (X n) 5 sample ≤ D)
    (ht : ∀ᵐ u ∂sample, Tendsto (fun n => X n u) atTop (𝓝 (L u))) :
    Tendsto (fun n => ∫ u, g (past s (c.approx n u)) * X n u ∂sample) atTop
      (𝓝 (∫ u, g (past s (c.limit u)) * L u ∂sample)) := by
  let A (n : ℕ) (u : Sample) := g (past s (c.approx n u)) * X n u
  let B (u : Sample) := g (past s (c.limit u)) * L u
  obtain ⟨ha,hb,ae⟩ := c.past_weighted s g hx ht
  exact tendsto_integral_of_L1' B (F:=A) (Eventually.of_forall fun n => (ha n).1.integrable (by norm_num))
    (tendsto_Lp_finite_of_tendsto_ae le_rfl (by simp) (fun n => (ha n).1.aestronglyMeasurable)
      (hb.mono_exponent (by norm_num)) (ui_of_five ha) ae)

theorem past_energy (h : ConditionHAt b σ γ) (hb : Measurable b) (hs : Measurable σ)
    (s T : ℝ≥0) (g : State →ᵇ ℝ) (ψ : SmoothTest) :
    Tendsto (fun n => ∫ u, g (past s (c.approx n u)) * c.energy n ψ T u ∂sample) atTop
      (𝓝 (∫ u, g (past s (c.limit u)) * c.finalEnergy ψ T u ∂sample)) :=
  c.past_expectation s g (c.energy_bounds h hs ψ T).choose_spec.1
    ((c.test_limits h hb hs).mono fun _ he => (he ψ T).2.2.1)

theorem past_cross (h : ConditionHAt b σ γ) (hb : Measurable b) (hs : Measurable σ)
    (s T : ℝ≥0) (g : State →ᵇ ℝ) (ψ : SmoothTest) {a : Plane → ℝ}
    (ha : Measurable a) {M : ℝ} (hm : ∀ z, ‖a z‖ ≤ M) :
    Tendsto (fun n => ∫ u, g (past s (c.approx n u)) *
      cross (regularizeState φ σ (c.index n)) ψ a (c.path n u) T ∂sample) atTop
      (𝓝 (∫ u, g (past s (c.limit u)) * cross σ ψ a (c.target u) T ∂sample)) := by
  obtain ⟨D,hD,_⟩ := c.energy_bounds h hs ψ T
  have hX (n) := cross_five (condition_regularized h hs φ (Nat.succ_pos (c.k n)))
    (measurable_regularizeState φ hs _) ψ T (c.ma n).fst ha hm (hD n)
  exact c.past_expectation s g hX ((c.test_limits h hb hs).mono fun _ he => (he ψ T).2.2.2 a ha ⟨M,hm⟩)

/-- Reduction of the remaining identification step to explicit moment tests.
No martingale representation assumption is needed here. -/
theorem weak_of_moments (h : ConditionHAt b σ γ) (hb : Measurable b) (hs : Measurable σ)
    (hm : ∀ ψ T, MemLp (residual b f ψ T ∘ c.target) 2 sample)
    (he : ∀ ψ T, (∫ u, residual b f ψ T (c.target u) ^ 2 ∂sample) =
      ∫ u, c.finalEnergy ψ T u ∂sample)
    (hx : ∀ ψ T, Mixed c.noise (testedDiffusion σ (readPath c.target) ψ) T
      (residual b f ψ T ∘ c.target)) :
    WeakSolution c.noise b σ f (readPath c.target) := by
  apply weak_of_fixed hb hs ⟨γ,h⟩ c.predictable (c.start.mono fun _ hu => hu.2)
  intro ψ T
  exact identify_local c.noise (c.predictable.testedDiffusion hs ψ) (c.final_mem h hs ψ T)
    (testedDiffusion_localL2 ⟨γ,h⟩ (path_tempered sample c.target) ψ) (hm ψ T) (he ψ T) (hx ψ T)

end Coupling
end SheTheorem.JointLaw
