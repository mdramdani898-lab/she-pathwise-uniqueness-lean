module
public import SheTheorem.WeakExistence.WeakCopy

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw
open Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {Y : Ω → FieldPath}

variable {Ξ : Type*} [m' : MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 m'} {U : WhiteNoise Q G} {Z : Ξ → FieldPath}

open Moments
variable {b σ : Coefficient} {φ : StateMollifier} {f : CTem} {T : ℝ≥0}

theorem Copy.ten (h : Copy W Y U Z) {β D : ℝ}
    (ht : TenBound P T 0 β D (readPath Y)) : TenBound Q T 0 β D (readPath Z) := by
  intro q
  let g (p : FieldPath) := p q.1.val q.2
  have mg : Measurable g := (CTem.continuous_joint_eval.comp
    ((continuous_eval_const q.1.val).prodMk (continuous_const (y:=q.2)))).measurable
  have mp : MeasurePreserving Y P (P.map Y) := ⟨measurable_path h.src,rfl⟩
  have mq : MeasurePreserving Z Q (P.map Y) := ⟨measurable_path h.dst,h.paths.symm⟩
  have hv := (memLp_map_measure_iff (p:=10) mg.aestronglyMeasurable mp.aemeasurable).mpr (ht q).1
  refine ⟨hv.comp_measurePreserving mq,?_⟩
  have eq : lpNorm (g ∘ Z) 10 Q = lpNorm (g ∘ Y) 10 P := by
    rw [← toReal_eLpNorm,← toReal_eLpNorm,eLpNorm_comp_measurePreserving mg.aestronglyMeasurable mq,
      eLpNorm_comp_measurePreserving mg.aestronglyMeasurable mp]
  exact (mul_le_mul_of_nonneg_left eq.le (weight_pos _ _ _).le).trans (ht q).2

theorem Coupling.ten (c : Coupling W b σ φ f) (T : ℝ≥0) (β : PositiveExponent) :
    ∃ D, (∀ n, TenBound sample T 0 β.val D (readPath (c.path n))) ∧
      TenBound sample T 0 β.val D (readPath c.target) := by
  obtain ⟨D,_,hD⟩ := (c.family T).bounds β
  have ha (n) : TenBound sample T 0 β.val D (readPath (c.path n)) :=
    (c.copy n).ten (hD _ (Nat.succ_pos _)).1
  refine ⟨D,ha,fun q => ?_⟩
  have he : ∀ᵐ u ∂sample, Tendsto (fun n => c.path n u q.1 q.2) atTop
      (𝓝 (c.target u q.1 q.2)) := by
    filter_upwards [c.conv] with u hu
    exact value_limit ((continuous_fst.tendsto _).comp hu) q.1 q.2
  have hl := closed_bound (p:=10) (M:=D / weight 0 β.val q) (tendstoInMeasure_of_tendsto_ae (fun n => (ha n q).1.aestronglyMeasurable) he)
    (fun n => ⟨(ha n q).1,(le_div_iff₀' (weight_pos _ _ _)).mpr (ha n q).2⟩)
  exact ⟨hl.1,(le_div_iff₀' (weight_pos _ _ _)).mp hl.2⟩

end SheTheorem.JointLaw
