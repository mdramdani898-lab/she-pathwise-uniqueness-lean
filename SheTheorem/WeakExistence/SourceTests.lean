module
public import SheTheorem.WeakExistence.CrossFubini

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
variable (c : Coupling W b σ φ f) {γ : ℝ} [F.IsRightContinuous] [F.IsComplete P]

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem copy_mem (h : ConditionHAt b σ γ) (hs : Measurable σ)
    (n : ℕ) (ψ : SmoothTest) (T : ℝ≥0) :
    MemLp (zeroExtendField (timeWindow 0 T (testedDiffusion
      (regularizeState φ σ (c.index n)) (readPath (c.path n)) ψ)))
      2 (volume.prod (sample.prod volume)) :=
  window_mem ((c.copy n).dst.testedDiffusion (measurable_regularizeState φ hs _) ψ)
    (testedDiffusion_localL2 (condition_regularized h hs φ (Nat.succ_pos (c.k n)))
      (path_tempered sample (c.path n)) ψ T) ((c.energy_bounds h hs ψ T).choose_spec.1 n).1

/-- This reduction requires the original test equation. No equation on the
Skorokhod space is assumed. -/
theorem copy_window (h : ConditionHAt b σ γ) (hb : Measurable b) (hs : Measurable σ)
    {n : ℕ} (hw : WeakSolution W b (regularizeState φ σ (c.index n)) f
      (readPath (c.source (c.index n)))) (ψ : SmoothTest) (T : ℝ≥0) :
    (residual b f ψ T ∘ c.path n) =ᵐ[sample]
      (predictableIntegral (c.R n)
        (((c.copy n).dst.testedDiffusion (measurable_regularizeState φ hs _) ψ).timeWindow 0 T)
        (c.copy_mem h hs n ψ T) : Sample → ℝ) := by
  have hv := (c.copy n).weak hb (measurable_regularizeState φ hs _)
    (condition_regularized h hs φ (Nat.succ_pos _)) hw
  refine Filter.EventuallyEq.trans ?_ (local_window (c.R n) (hv.domain ψ).predictable
    (c.copy_mem h hs n ψ T) (hv.domain ψ).localL2)
  exact (hv.equation ψ).mono fun _ he => sub_eq_iff_eq_add'.mpr (he T)

theorem pure_of_source (h : ConditionHAt b σ γ) (hb : Measurable b) (hs : Measurable σ)
    (hw : ∀ n, WeakSolution W b (regularizeState φ σ (c.index n)) f
      (readPath (c.source (c.index n)))) (ψ : SmoothTest) (T : ℝ≥0) :
    (∫ u, residual b f ψ T (c.target u) ^ 2 ∂sample) = ∫ u, c.finalEnergy ψ T u ∂sample := by
  have ht := c.past_energy h hb hs 0 T 1 ψ
  simp only [show ∀ x, (1 : State →ᵇ ℝ) x = 1 from fun _ => rfl,one_mul] at ht
  apply tendsto_nhds_unique (c.residual_second h hb hs ψ T)
  apply ht.congr
  intro n
  have he := c.copy_window h hb hs (hw n) ψ T
  have hi := norm_integral_energy (c.R n)
    ((c.copy n).dst.testedDiffusion (measurable_regularizeState φ hs _) ψ) (c.copy_mem h hs n ψ T)
  unfold energy
  rw [← hi,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he] with u hu
  simp only [Function.comp_apply] at hu
  simp only [Real.inner_apply,← hu,sq]

theorem past_of_source (h : ConditionHAt b σ γ) (hb : Measurable b) (hs : Measurable σ)
    (hw : ∀ n, WeakSolution W b (regularizeState φ σ (c.index n)) f
      (readPath (c.source (c.index n)))) (ψ : SmoothTest) {s t T : ℝ≥0}
    (hst : s ≤ t) (htT : t ≤ T) (D : SpatialCell) (g : State →ᵇ ℝ) :
    (∫ u, (g (past s (c.limit u)) * residual b f ψ T (c.target u)) *
      c.noise.value (D.rectangle s t) u ∂sample) =
    ∫ u, g (past s (c.limit u)) * cross σ ψ (cellProbe D s t) (c.target u) T ∂sample := by
  have ma : Measurable (cellProbe D s t) := measurable_const.indicator (D.rectangle s t).measurable
  have ba (z) : ‖cellProbe D s t z‖ ≤ 1 := by
    by_cases hz : z ∈ (D.rectangle s t).carrier <;> simp [cellProbe,hz]
  apply tendsto_nhds_unique (c.past_mixed h hb hs s T g ψ (D.rectangle s t))
  apply (c.past_cross h hb hs s T g ψ ma ba).congr
  intro n
  let η := g ∘ (past s ∘ c.approx n)
  have ha : Measurable[usual sample (c.ma n) s] η :=
    g.continuous.measurable.comp (history_meas (P:=sample) (c.ma n) s)
  have hm : MemLp η 2 sample :=
    (memLp_const ‖g‖).mono' (ha.mono ((usual sample (c.ma n)).le s) le_rfl).aestronglyMeasurable
      (ae_of_all _ fun _ => g.norm_coe_le_norm _)
  have hi := mixed_integral (c.R n)
    ((c.copy n).dst.testedDiffusion (measurable_regularizeState φ hs _) ψ)
    (c.copy_mem h hs n ψ T) s t hst htT D η ha hm
  refine (density_cross hst D ha hm ψ (c.copy_mem h hs n ψ T)).symm.trans (hi.symm.trans ?_)
  apply integral_congr_ae
  filter_upwards [c.copy_window h hb hs (hw n) ψ T] with u hu
  simp only [Function.comp_apply] at hu
  simp only [blockIntegral,η,Function.comp_apply,← hu]
  ring

end Coupling
end SheTheorem.JointLaw
