module

public import SheTheorem.CTem
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Algebra.Order.Archimedean

@[expose] public section
open Filter Topology
open scoped BoundedContinuousFunction
noncomputable section
namespace SheTheorem.CTem

theorem continuous_joint_eval : Continuous (fun p : CTem × ℝ => p.1 p.2) := by
  let μ : PositiveExponent := ⟨1, zero_lt_one⟩
  have hweighted : Continuous (fun f : CTem => f.weighted μ) :=
    (continuous_iff_weighted.mp (continuous_id : Continuous (id : CTem → CTem))) μ
  have hn : Continuous (fun p : CTem × ℝ => p.1.weighted μ p.2) :=
    (hweighted.comp continuous_fst).eval continuous_snd
  have hw : Continuous (fun p : CTem × ℝ => temWeight μ p.2) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).comp continuous_snd
  have hne (p : CTem × ℝ) : temWeight μ p.2 ≠ 0 := Real.exp_ne_zero _
  have heq : (fun p : CTem × ℝ => p.1 p.2) =
      (fun p : CTem × ℝ => p.1.weighted μ p.2 / temWeight μ p.2) := by
    funext p
    rw [weighted_apply]
    field_simp [hne p]
  rw [heq]
  exact hn.div hw hne

/-- A countable cofinal family for the positive exponential seminorms. -/
def seqExponent (n : ℕ) : PositiveExponent :=
  ⟨1 / ((n : ℝ) + 1), by positivity⟩

theorem exists_seqExponent_le (μ : PositiveExponent) :
    ∃ n : ℕ, (seqExponent n).val ≤ μ.val := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / μ.val)
  refine ⟨n, ?_⟩
  change 1 / ((n : ℝ) + 1) ≤ μ.val
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
  calc
    1 ≤ (n : ℝ) * μ.val := ((div_lt_iff₀ μ.property).mp hn).le
    _ ≤ ((n : ℝ) + 1) * μ.val :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) μ.property.le
    _ = μ.val * ((n : ℝ) + 1) := mul_comm _ _

theorem weighted_dist_le_of_exponent_le (f g : CTem) {ν μ : PositiveExponent}
    (h : ν.val ≤ μ.val) :
    dist (f.weighted μ) (g.weighted μ) ≤ dist (f.weighted ν) (g.weighted ν) := by
  apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
  intro x
  have hw : temWeight μ x ≤ temWeight ν x := by
    unfold temWeight
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (abs_nonneg x))
  have hd (a : PositiveExponent) :
      dist (f.weighted a x) (g.weighted a x) = temWeight a x * |f x - g x| := by
    simp only [weighted_apply, Real.dist_eq, ← mul_sub, abs_mul]
    rw [abs_of_pos (show 0 < temWeight a x from Real.exp_pos _)]
  calc
    dist (f.weighted μ x) (g.weighted μ x) ≤ dist (f.weighted ν x) (g.weighted ν x) := by
      rw [hd μ, hd ν]
      exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    _ ≤ _ := BoundedContinuousFunction.dist_coe_le_dist _

def seqCoordinates (f : CTem) (n : ℕ) : ℝ →ᵇ ℝ := f.weighted (seqExponent n)

/-- Convergence in countably many coordinates is equivalent to convergence in
the topology induced by the full family of positive weights. -/
theorem tendsto_iff_seqCoordinates {ι : Type*} {l : Filter ι} {u : ι → CTem} {f : CTem} :
    Tendsto u l (𝓝 f) ↔ ∀ n, Tendsto (fun i => (u i).seqCoordinates n) l
      (𝓝 (f.seqCoordinates n)) := by
  have hi : IsInducing weighted := ⟨rfl⟩
  rw [hi.tendsto_nhds_iff,tendsto_pi_nhds]
  refine ⟨fun h n => h (seqExponent n),fun h μ => ?_⟩
  obtain ⟨n,hn⟩ := exists_seqExponent_le μ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (h n) ε hε] with i hi
  exact lt_of_le_of_lt (weighted_dist_le_of_exponent_le (u i) f hn) hi

theorem isEmbedding_seqCoordinates : IsEmbedding seqCoordinates := by
  constructor
  · apply isInducing_iff_nhds.mpr
    intro f
    apply le_antisymm
    · rw [← tendsto_iff_comap,tendsto_pi_nhds]
      exact tendsto_iff_seqCoordinates.mp (tendsto_id (x := 𝓝 f))
    · change Tendsto id (comap seqCoordinates (𝓝 (seqCoordinates f))) (𝓝 f)
      exact tendsto_iff_seqCoordinates.mpr (tendsto_pi_nhds.mp tendsto_comap)
  · intro f g he
    apply CTem.ext
    intro x
    have hx := congrArg (fun c : ℕ → ℝ →ᵇ ℝ => c 0 x) he
    exact mul_left_cancel₀ (show temWeight (seqExponent 0) x ≠ 0 from Real.exp_ne_zero _) hx

theorem continuous_iff_seqCoordinates {A : Type*} [TopologicalSpace A] {u : A → CTem} :
    Continuous u ↔ ∀ n, Continuous (fun i => (u i).seqCoordinates n) :=
  isEmbedding_seqCoordinates.isInducing.continuous_iff.trans continuous_pi_iff

theorem metrizable : TopologicalSpace.MetrizableSpace CTem :=
  isEmbedding_seqCoordinates.metrizableSpace

/-- The closed compatibility relations recover one continuous function, whose
bounds at arbitrary exponents follow from the countable family. -/
theorem isClosedEmbedding_seqCoordinates : IsClosedEmbedding seqCoordinates := by
  refine ⟨isEmbedding_seqCoordinates, ?_⟩
  let E := ℕ → ℝ →ᵇ ℝ
  let C (n : ℕ) (x : ℝ) := {p : E |
    temWeight (seqExponent n) x * (p 0 x / temWeight (seqExponent 0) x) = p n x}
  have hC (n : ℕ) (x : ℝ) : IsClosed (C n x) := by
    have hev (i : ℕ) : Continuous (fun p : E => p i x) :=
      (continuous_apply i).eval continuous_const
    exact isClosed_eq (continuous_const.mul ((hev 0).div_const _)) (hev n)
  have hr : Set.range seqCoordinates = ⋂ n, ⋂ x, C n x := by
    ext p
    simp only [Set.mem_iInter]
    constructor
    · rintro ⟨f,rfl⟩ n x
      change temWeight (seqExponent n) x *
        (temWeight (seqExponent 0) x * f x / temWeight (seqExponent 0) x) = _
      rw [mul_div_cancel_left₀ _ (show temWeight (seqExponent 0) x ≠ 0 from Real.exp_ne_zero _)]
      rfl
    · intro hp
      let f : C(ℝ, ℝ) := ⟨fun x => p 0 x / temWeight (seqExponent 0) x,
        (p 0).continuous.div (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
          (fun _ => Real.exp_ne_zero _)⟩
      have he (n : ℕ) (x : ℝ) : temWeight (seqExponent n) x * f x = p n x := hp n x
      have hb (μ : PositiveExponent) : ∃ B : ℝ, ∀ x, temWeight μ x * |f x| ≤ B := by
        obtain ⟨n,hn⟩ := exists_seqExponent_le μ
        refine ⟨‖p n‖,fun x => ?_⟩
        have hw : temWeight μ x ≤ temWeight (seqExponent n) x :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hn) (abs_nonneg x))
        apply le_trans (mul_le_mul_of_nonneg_right hw (abs_nonneg _))
        have ha := (p n).norm_coe_le_norm x
        rwa [Real.norm_eq_abs,← he,abs_mul,abs_of_pos
          (show 0 < temWeight (seqExponent n) x from Real.exp_pos _)] at ha
      refine ⟨⟨f,hb⟩,funext fun n => ?_⟩
      exact BoundedContinuousFunction.ext (he n)
  rw [hr]
  exact isClosed_iInter fun n => isClosed_iInter (hC n)

theorem completelyMetrizable : TopologicalSpace.IsCompletelyMetrizableSpace CTem :=
  isClosedEmbedding_seqCoordinates.IsCompletelyMetrizableSpace

end SheTheorem.CTem
