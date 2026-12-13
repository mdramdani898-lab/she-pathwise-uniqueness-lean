module
public import SheTheorem.WeakExistence.TestMoments
public import Mathlib.MeasureTheory.Function.UniformIntegrable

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

omit [IsProbabilityMeasure P] in
theorem ui_below_five {p : ℝ≥0∞} (hp : 0 < p) (hp5 : p < 5) {X : ℕ → Ω → ℝ} (hX : ∀ i, MemLp (X i) 5 P ∧ lpNorm (X i) 5 P ≤ D) :
    UnifIntegrable X p P := by
  let r : ℝ := 1 / p.toReal - 1 / (5 : ℝ≥0∞).toReal
  have hr : 0 < r := sub_pos.mpr (one_div_lt_one_div_of_lt
    (ENNReal.toReal_pos hp.ne' (hp5.trans (by simp)).ne) (ENNReal.toReal_strict_mono (by simp) hp5))
  have he : Tendsto (fun ε : ℝ≥0∞ => ENNReal.ofReal D * ε ^ r) (𝓝 0) (𝓝 0) := by
    have hh := (ENNReal.continuous_rpow_const (y:=r)).tendsto 0
    simpa [ENNReal.zero_rpow_of_pos hr] using
      (ENNReal.Tendsto.const_mul hh (a:=ENNReal.ofReal D) (Or.inr ENNReal.ofReal_ne_top))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ => bot_le)
  intro ε
  apply iSup_le
  intro i
  refine iSup_le fun S => iSup_le fun hS => ?_
  have hi := (hX i).1
  apply (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp5.le
    (hi.aestronglyMeasurable.restrict (s:=S))).trans
  rw [Measure.restrict_apply_univ]
  apply mul_le_mul' _ (ENNReal.rpow_le_rpow hS hr.le)
  apply (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
  rw [ENNReal.le_ofReal_iff_toReal_le hi.ne (lpNorm_nonneg.trans (hX i).2),toReal_eLpNorm]
  exact (hX i).2

omit [IsProbabilityMeasure P] in
theorem ui_of_five {X : ℕ → Ω → ℝ} (hX : ∀ i, MemLp (X i) 5 P ∧ lpNorm (X i) 5 P ≤ D) :
    UnifIntegrable X 1 P := ui_below_five zero_lt_one (by norm_num) hX

namespace Coupling
variable (c : Coupling W b σ φ f) {γ : ℝ}

def energy (n : ℕ) (ψ : SmoothTest) (T : ℝ≥0) :=
  realEnergy (testedDiffusion (regularizeState φ σ (c.index n)) (readPath (c.path n)) ψ) T

def finalEnergy (ψ : SmoothTest) (T : ℝ≥0) :=
  realEnergy (testedDiffusion σ (readPath c.target) ψ) T

theorem energy_bounds (h : ConditionHAt b σ γ) (hs : Measurable σ)
    (ψ : SmoothTest) (T : ℝ≥0) :
    ∃ D, (∀ n, MemLp (c.energy n ψ T) 5 sample ∧ lpNorm (c.energy n ψ T) 5 sample ≤ D) ∧
      MemLp (c.finalEnergy ψ T) 5 sample ∧ lpNorm (c.finalEnergy ψ T) 5 sample ≤ D := by
  obtain ⟨D,ha,hl⟩ := c.ten T ⟨1,zero_lt_one⟩
  obtain ⟨C,L,K,a,r,hT⟩ := h.2 T
  refine ⟨costTest T ψ C 1 D,fun n => ?_,?_⟩
  · exact energy_five (c.ma n).fst (ha n) (measurable_regularizeState φ hs _)
      (fun _ ht => hT.regularized_growth φ hs (Nat.succ_pos (c.k n)) ht)
      (condition_regularized h hs φ (Nat.succ_pos _)) ψ
  · apply energy_five c.ml.fst hl hs _ ⟨γ,h⟩ ψ
    intro t ht x z
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans
      ((hT.growth _ ht x z).trans (mul_le_mul_of_nonneg_left (by linarith) C.coe_nonneg))

theorem energy_vitali (h : ConditionHAt b σ γ) (hb : Measurable b) (hs : Measurable σ)
    (ψ : SmoothTest) (T : ℝ≥0) :
    UnifIntegrable (fun n => c.energy n ψ T) 1 sample ∧
    Tendsto (fun n => eLpNorm (c.energy n ψ T - c.finalEnergy ψ T) 1 sample) atTop (𝓝 0) := by
  obtain ⟨D,ha,hl⟩ := c.energy_bounds h hs ψ T
  have hu := ui_of_five ha
  exact ⟨hu,tendsto_Lp_finite_of_tendsto_ae le_rfl (by simp)
    (fun n => (ha n).1.aestronglyMeasurable) (hl.1.mono_exponent (by norm_num)) hu
    ((c.test_limits h hb hs).mono fun _ he => (he ψ T).2.2.1)⟩

theorem final_mem (h : ConditionHAt b σ γ) (hs : Measurable σ)
    (ψ : SmoothTest) (T : ℝ≥0) :
    MemLp (zeroExtendField (timeWindow 0 T (testedDiffusion σ (readPath c.target) ψ)))
      2 (volume.prod (sample.prod volume)) :=
  window_mem (c.predictable.testedDiffusion hs ψ)
    (testedDiffusion_localL2 ⟨γ,h⟩ (path_tempered sample c.target) ψ T)
    (c.energy_bounds h hs ψ T).choose_spec.2.1

end Coupling
end SheTheorem.JointLaw
