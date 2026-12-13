module

public import SheTheorem.WeakExistence.CTemCoordinates
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Topology Filter TopologicalSpace
open scoped NNReal OnePoint
noncomputable section
namespace SheTheorem.CTem

theorem temWeight_decay (μ : PositiveExponent) :
    Tendsto (temWeight μ) (cocompact ℝ) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => μ.val * ‖x‖) (cocompact ℝ) atTop :=
    (tendsto_const_mul_atTop_of_pos μ.property).2 tendsto_norm_cocompact_atTop
  unfold temWeight
  simpa only [Function.comp_def, Real.norm_eq_abs, ← neg_mul] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp h

/-- The smaller exponent controls the tail in each weighted coordinate. -/
theorem weighted_decay (f : CTem) (μ : PositiveExponent) :
    Tendsto (f.weighted μ) (cocompact ℝ) (𝓝 0) := by
  let ν : PositiveExponent := ⟨μ.val / 2, half_pos μ.property⟩
  obtain ⟨M, hM⟩ := f.bounded ν
  have h : Tendsto (fun x => temWeight ν x * M) (cocompact ℝ) (𝓝 0) := by
    simpa using (temWeight_decay ν).mul_const M
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds hε)] with x hx
  have hw : temWeight μ x = temWeight ν x * temWeight ν x := by
    unfold temWeight
    rw [← Real.exp_add]
    congr 1
    dsimp [ν]
    ring
  rw [Real.dist_eq, sub_zero, weighted_apply, abs_mul,
    abs_of_pos (show 0 < temWeight μ x from Real.exp_pos _), hw, mul_assoc]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hM x) (Real.exp_pos _).le) hx

def extended (f : CTem) (μ : PositiveExponent) : C(OnePoint ℝ, ℝ) :=
  OnePoint.continuousMapMk (f.weighted μ).toContinuousMap 0
    (by rw [coclosedCompact_eq_cocompact]; exact weighted_decay f μ)

@[simp] theorem extended_infty (f : CTem) (μ : PositiveExponent) :
    f.extended μ ∞ = 0 := rfl

@[simp] theorem extended_coe (f : CTem) (μ : PositiveExponent) (x : ℝ) :
    f.extended μ x = f.weighted μ x := rfl

theorem dist_extended (f g : CTem) (μ : PositiveExponent) :
    dist (f.extended μ) (g.extended μ) = dist (f.weighted μ) (g.weighted μ) := by
  apply le_antisymm
  · rw [ContinuousMap.dist_le_iff_of_nonempty, OnePoint.forall]
    exact ⟨by simp, fun x => by rw [extended_coe, extended_coe]; exact BoundedContinuousFunction.dist_coe_le_dist x⟩
  · apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
    intro x
    rw [← extended_coe, ← extended_coe]
    exact ContinuousMap.dist_apply_le_dist (x : OnePoint ℝ)

/-- Distances to two distinct centers, exponentiated with negative sign,
separate real points and vanish at the added point. -/
private def bump (a : ℝ) : C(OnePoint ℝ, ℝ) :=
  OnePoint.continuousMapMk
    ⟨fun x => Real.exp (-|x - a|),
      Real.continuous_exp.comp (continuous_id.sub continuous_const).abs.neg⟩ 0 (by
        rw [coclosedCompact_eq_cocompact]
        have ht := (Homeomorph.subRight a).isClosedEmbedding.tendsto_cocompact
        have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_norm_cocompact_atTop.comp ht)
        simpa only [Function.comp_def, Real.norm_eq_abs, Homeomorph.subRight_apply,
          ContinuousMap.coe_mk] using h)

theorem onePointReal_secondCountable : SecondCountableTopology (OnePoint ℝ) := by
  have hc : Continuous (fun x => (bump 0 x, bump 1 x)) :=
    (bump 0).continuous.prodMk (bump 1).continuous
  suffices hi : Function.Injective (fun x => (bump 0 x, bump 1 x)) from
    (hc.isClosedEmbedding hi).isEmbedding.secondCountableTopology
  intro x y he
  have h₀ := congrArg Prod.fst he
  have h₁ := congrArg Prod.snd he
  induction x using OnePoint.rec <;> induction y using OnePoint.rec
  · rfl
  · exact False.elim (Real.exp_ne_zero _ h₀.symm)
  · exact False.elim (Real.exp_ne_zero _ h₀)
  · rename_i x y
    have e₀ : |x - 0| = |y - 0| := neg_injective (Real.exp_injective h₀)
    have e₁ : |x - 1| = |y - 1| := neg_injective (Real.exp_injective h₁)
    have s₀ := congrArg (fun r : ℝ => r ^ 2) e₀
    have s₁ := congrArg (fun r : ℝ => r ^ 2) e₁
    simp only [sq_abs] at s₀ s₁
    exact congrArg (fun r : ℝ => (r : OnePoint ℝ)) (by nlinarith)

def compactCoordinates (f : CTem) (n : ℕ) := f.extended (seqExponent n)

theorem tendsto_iff_compactCoordinates {ι : Type*} {l : Filter ι} {u : ι → CTem} {f : CTem} :
    Tendsto u l (𝓝 f) ↔ Tendsto (compactCoordinates ∘ u) l (𝓝 (compactCoordinates f)) := by
  rw [tendsto_iff_seqCoordinates, tendsto_pi_nhds]
  simp only [Metric.tendsto_nhds, Function.comp_apply, compactCoordinates, seqCoordinates,
    dist_extended]

theorem isEmbedding_compactCoordinates : IsEmbedding compactCoordinates := by
  constructor
  · apply isInducing_iff_nhds.mpr
    intro f
    apply le_antisymm
    · rw [← tendsto_iff_comap]
      exact tendsto_iff_compactCoordinates.mp (tendsto_id (x := 𝓝 f))
    · change Tendsto id (comap compactCoordinates (𝓝 (compactCoordinates f))) (𝓝 f)
      exact tendsto_iff_compactCoordinates.mpr tendsto_comap
  · intro f g he
    apply CTem.ext
    intro x
    have hx := congrArg (fun c : ℕ → C(OnePoint ℝ, ℝ) => c 0 x) he
    exact mul_left_cancel₀ (show temWeight (seqExponent 0) x ≠ 0 from Real.exp_ne_zero _) hx

theorem secondCountable : SecondCountableTopology CTem := by
  let := onePointReal_secondCountable
  exact isEmbedding_compactCoordinates.secondCountableTopology

theorem separable : SeparableSpace CTem := by
  let := secondCountable
  infer_instance

theorem polishSpace : PolishSpace CTem := by
  let := completelyMetrizable
  let := secondCountable
  infer_instance

theorem pathPolishSpace : PolishSpace C(ℝ≥0, CTem) := by
  let := polishSpace
  let := upgradeIsCompletelyMetrizable CTem
  infer_instance

/-- The Borel structures here are exactly those from the weighted topology and
compact convergence. No global measurable-space instance is imposed. -/
theorem standardBorel : @StandardBorelSpace CTem (borel CTem) := by
  let := polishSpace
  let : MeasurableSpace CTem := borel CTem
  have : BorelSpace CTem := ⟨rfl⟩
  infer_instance

theorem pathStandardBorel :
    @StandardBorelSpace C(ℝ≥0, CTem) (borel C(ℝ≥0, CTem)) := by
  let := pathPolishSpace
  let : MeasurableSpace C(ℝ≥0, CTem) := borel C(ℝ≥0, CTem)
  have : BorelSpace C(ℝ≥0, CTem) := ⟨rfl⟩
  infer_instance

end SheTheorem.CTem
