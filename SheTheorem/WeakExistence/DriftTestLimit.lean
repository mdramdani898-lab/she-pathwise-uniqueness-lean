module
public import SheTheorem.WeakExistence.PathTestLimit
public import SheTheorem.WalshWindowEnergy

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw
open Picard
variable {b σ : Coefficient} {γ : ℝ} {k : ℕ → ℕ} {φ : StateMollifier}
    {p : ℕ → FieldPath} {v : FieldPath} {T : ℝ≥0}

theorem pair_limit {g : ℕ → ℝ → ℝ} {g₀ ψ : ℝ → ℝ} {B : ℝ}
    (hψ : Continuous ψ) (hk : HasCompactSupport ψ)
    (hm : ∀ n, Measurable (g n)) (hb : ∀ n x, x ∈ tsupport ψ → |g n x| ≤ B)
    (ht : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (g₀ x))) :
    (∀ n, ‖spacePair (g n) ψ‖ ≤ ∫ x, B * ‖ψ x‖) ∧
    Tendsto (fun n => spacePair (g n) ψ) atTop (𝓝 (spacePair g₀ ψ)) := by
  have hi := (hψ.integrable_of_hasCompactSupport (μ:=volume) hk).norm.const_mul B
  have hd (n) : ∀ᵐ x ∂volume, ‖g n x * ψ x‖ ≤ B * ‖ψ x‖ := by
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ tsupport ψ
    · rw [norm_mul, Real.norm_eq_abs (g n x)]
      exact mul_le_mul_of_nonneg_right (hb n x hx) (norm_nonneg _)
    simp [image_eq_zero_of_notMem_tsupport hx]
  exact ⟨fun n => norm_integral_le_of_norm_le hi (hd n),
    tendsto_integral_of_dominated_convergence _ (fun n =>
      ((hm n).mul hψ.measurable).aestronglyMeasurable) hi hd
      (ae_of_all _ fun x => (ht x).mul_const _)⟩

theorem pair_path_limit (hp : Tendsto p atTop (𝓝 v)) (ψ : SmoothTest) (t : ℝ≥0) :
    Tendsto (fun n => spacePair (p n t) ψ.val) atTop (𝓝 (spacePair (v t) ψ.val)) := by
  obtain ⟨B,_,hB⟩ := path_bound hp t ψ.compact.isCompact
  exact (pair_limit (g:=fun n => p n t) ψ.smooth.continuous ψ.compact
    (fun n => (p n t).toContinuousMap.continuous.measurable)
    (fun n => hB n t le_rfl) (value_limit hp t)).2

theorem plane_value (v : FieldPath) :
    Measurable (fun z : ℝ × ℝ => v z.1.toNNReal z.2) :=
  (CTem.continuous_path_eval v.continuous).measurable.comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)

theorem plane_coeff {b : Coefficient} (hb : Measurable b) (v : FieldPath) :
    Measurable (fun z : ℝ × ℝ => b (z.1.toNNReal,z.2,v z.1.toNNReal z.2)) :=
  hb.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk
    (measurable_snd.prodMk (plane_value v)))

theorem drift_path_limit (h : ConditionHAt b σ γ) (hb : Measurable b)
    (hp : Tendsto p atTop (𝓝 v)) (ψ : SmoothTest) (T : ℝ≥0) :
    Tendsto (fun n => driftIntegral b (readPath id) ψ (p n) T) atTop
      (𝓝 (driftIntegral b (readPath id) ψ v T)) := by
  obtain ⟨B,_,hB⟩ := path_bound hp T ψ.compact.isCompact
  obtain ⟨D,_,hD⟩ := path_bound hp T ψ.compact.deriv.deriv.isCompact
  obtain ⟨C,L,K,a,r,H⟩ := h.2 T
  let E := (C:ℝ) * (1+B)
  let M := ‖(1/2:ℝ)‖ * (∫ x, D * ‖ψ.second x‖) + ∫ x, E * ‖ψ x‖
  have hm (y : FieldPath) : Measurable (weakDrift b (readPath id) ψ y) :=
    (measurable_const.mul ((plane_value y).mul
      (ψ.second_continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable).add
      ((plane_coeff hb y).mul (ψ.smooth.continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have aux (s : ℝ) (hs : s ∈ Ioc (0:ℝ) T) :
      (∀ n, ‖weakDrift b (readPath id) ψ (p n) s‖ ≤ M) ∧
      Tendsto (fun n => weakDrift b (readPath id) ψ (p n) s) atTop
        (𝓝 (weakDrift b (readPath id) ψ v s)) := by
    have ht := Real.toNNReal_le_iff_le_coe.mpr hs.2
    let t := s.toNNReal
    have hv (n) := (p n t).toContinuousMap.continuous.measurable
    have h₁ := pair_limit (g:=fun n => p n t) ψ.second_continuous ψ.compact.deriv.deriv hv
      (fun n => hD n t ht) (value_limit hp t)
    let g (n : ℕ) (x : ℝ) := b (t,x,p n t x)
    have bg (n x) (hx : x ∈ tsupport ψ.val) : |g n x| ≤ E :=
      (le_add_of_nonneg_right (abs_nonneg _)).trans ((H.growth t ht x (p n t x)).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right (hB n t ht x hx) 1) C.coe_nonneg))
    have h₂ := pair_limit (g:=g) (g₀:=fun x => b (t,x,v t x)) ψ.smooth.continuous ψ.compact
      (fun n => hb.comp (measurable_const.prodMk (measurable_id.prodMk (hv n)))) bg
      (fun x => drift_limit h (value_limit hp t x) t x)
    refine ⟨fun n => ?_,(h₁.2.const_mul (1/2:ℝ)).add h₂.2⟩
    unfold weakDrift
    apply (norm_add_le ..).trans
    rw [norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h₁.1 n) (norm_nonneg _)) (h₂.1 n)
  exact tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n => (hm (p n)).aestronglyMeasurable) (integrableOn_const measure_Ioc_lt_top.ne)
    (fun n => (ae_restrict_mem measurableSet_Ioc).mono fun s hs => (aux s hs).1 n)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => (aux s hs).2)

end SheTheorem.JointLaw
