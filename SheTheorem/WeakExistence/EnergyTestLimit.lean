module
public import SheTheorem.WeakExistence.DriftTestLimit
public import SheTheorem.WalshWindowEnergy

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw
open Picard
variable {b σ : Coefficient} {γ : ℝ} {k : ℕ → ℕ} {φ : StateMollifier}
    {p : ℕ → FieldPath} {v : FieldPath} {T : ℝ≥0}

def tested (σ : Coefficient) (ψ : SmoothTest) (v : FieldPath) (z : ℝ × ℝ) :=
  ψ z.2 * σ (z.1.toNNReal,z.2,v z.1.toNNReal z.2)

theorem tested_meas (hs : Measurable σ) (ψ : SmoothTest) (v : FieldPath) :
    Measurable (tested σ ψ v) :=
  (ψ.smooth.continuous.measurable.comp measurable_snd).mul (plane_coeff hs v)

theorem energy_accum (hs : Measurable σ) (h : ConditionH b σ)
    (ψ : SmoothTest) (v : FieldPath) (T : ℝ≥0) :
    realEnergy (testedDiffusion σ (readPath id) ψ) T v =
      accum (fun z => (tested σ ψ v z)^2) T := by
  let H := testedDiffusion σ (readPath (id : FieldPath → FieldPath)) ψ
  have hf : pathEnergy H T v ≠ ∞ :=
    (testedDiffusion_localL2 h (path_tempered sample (fun _ => v)) ψ T).exists.choose_spec
  have hm : Measurable (spatialEnergy H v) :=
    ((tested_meas hs ψ v).pow_const 2).eNorm.lintegral_prod_right'
  change (∫⁻ s in Ioc (0:ℝ) T, spatialEnergy H v s).toReal = _
  unfold accum
  rw [← integral_toReal hm.aemeasurable (ae_lt_top hm hf)]
  apply integral_congr_ae
  filter_upwards [] with s
  have ms : Measurable (fun x => (tested σ ψ v (s,x)) ^ 2) :=
    ((tested_meas hs ψ v).comp ((measurable_const (a:=s)).prodMk measurable_id)).pow_const 2
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) ms.aestronglyMeasurable]
  unfold spatialEnergy
  simp only [Real.eNorm_eq_ofReal (sq_nonneg _)]
  rfl

theorem tested_bound (h : ConditionHAt b σ γ) (hs : Measurable σ) (φ : StateMollifier)
    (hk : ∀ i, 0 < k i) (hp : Tendsto p atTop (𝓝 v)) (ψ : SmoothTest) (T : ℝ≥0) :
    ∃ D : ℝ → ℝ, Integrable D volume ∧ Integrable (fun x => D x ^ 2) volume ∧
      ∀ i (s : ℝ), s.toNNReal ≤ T → ∀ x, ‖tested (regularizeState φ σ (k i)) ψ (p i) (s,x)‖ ≤ D x := by
  obtain ⟨B,_,hB⟩ := path_bound hp T ψ.compact.isCompact
  obtain ⟨C,L,K,a,r,H⟩ := h.2 T
  let D (x : ℝ) := ‖ψ x‖ * (C * (2+B))
  have hc : Continuous D := ψ.smooth.continuous.norm.mul continuous_const
  have hc' : HasCompactSupport D := ψ.compact.norm.mul_right
  refine ⟨D,hc.integrable_of_hasCompactSupport hc',?_,?_⟩
  · simp only [sq]
    exact (hc.mul hc).integrable_of_hasCompactSupport (hc'.mul_right (f':=D))
  intro i s ht x
  by_cases hx : x ∈ tsupport ψ.val
  · rw [tested,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg (ψ x))
    rw [Real.norm_eq_abs]
    exact (H.regularized_growth φ hs (hk i) ht x _).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (hB i _ ht x hx) 2) C.coe_nonneg)
  simp [tested,D,image_eq_zero_of_notMem_tsupport hx]

theorem tested_limit (h : ConditionHAt b σ γ) (hs : Measurable σ) (φ : StateMollifier)
    (ht : Tendsto k atTop atTop) (hp : Tendsto p atTop (𝓝 v)) (ψ : SmoothTest) (z : ℝ × ℝ) :
    Tendsto (fun n => tested (regularizeState φ σ (k n)) ψ (p n) z) atTop (𝓝 (tested σ ψ v z)) :=
  (diffusion_limit h hs φ ht (value_limit hp _ _) _ _).const_mul _

theorem energy_limit (h : ConditionHAt b σ γ) (hs : Measurable σ) (φ : StateMollifier)
    (hk : ∀ i, 0 < k i) (ht : Tendsto k atTop atTop) (hp : Tendsto p atTop (𝓝 v))
    (ψ : SmoothTest) (T : ℝ≥0) :
    Tendsto (fun n => realEnergy (testedDiffusion (regularizeState φ σ (k n)) (readPath id) ψ)
      T (p n)) atTop (𝓝 (realEnergy (testedDiffusion σ (readPath id) ψ) T v)) := by
  obtain ⟨D,_,hd,hB⟩ := tested_bound h hs φ hk hp ψ T
  simp_rw [fun n => energy_accum (measurable_regularizeState φ hs (k n))
    (condition_regularized h hs φ (hk n)) ψ (p n) T,energy_accum hs ⟨γ,h⟩ ψ v T]
  apply accum_limit (fun n => (tested_meas (measurable_regularizeState φ hs _) ψ (p n)).pow_const 2) hd
  · intro n s hT x
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB n s hT x) _
  · exact fun s x => (tested_limit h hs φ ht hp ψ (s,x)).pow 2

/-- Covariation density integrated against a bounded deterministic Borel probe,
including every dictionary cell and deterministic time restriction. -/
def cross (σ : Coefficient) (ψ : SmoothTest) (a : ℝ × ℝ → ℝ) (v : FieldPath) :=
  accum (fun z => tested σ ψ v z * a z)

theorem cross_limit (h : ConditionHAt b σ γ) (hs : Measurable σ) (φ : StateMollifier)
    (hk : ∀ i, 0 < k i) (ht : Tendsto k atTop atTop) (hp : Tendsto p atTop (𝓝 v))
    (ψ : SmoothTest) (T : ℝ≥0) {a : ℝ × ℝ → ℝ} (ha : Measurable a)
    {M : ℝ} (hb : ∀ z, ‖a z‖ ≤ M) :
    Tendsto (fun n => cross (regularizeState φ σ (k n)) ψ a (p n) T)
      atTop (𝓝 (cross σ ψ a v T)) := by
  obtain ⟨D,hd,_,hB⟩ := tested_bound h hs φ hk hp ψ T
  unfold cross
  apply accum_limit (fun n => (tested_meas (measurable_regularizeState φ hs _) ψ (p n)).mul ha)
    (hd.mul_const M)
  · intro n s hT x
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (hB n s hT x) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (hB n s hT x))
  · exact fun s x => (tested_limit h hs φ ht hp ψ (s,x)).mul_const _

end SheTheorem.JointLaw
