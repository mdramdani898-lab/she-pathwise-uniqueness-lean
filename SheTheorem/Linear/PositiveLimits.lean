module
public import SheTheorem.Linear.PositiveRows

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear.Ito
open WeightedConvolution HilbertIntegral Point


variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {f : α → ℝ} {g : ℕ → α → ℝ}

theorem ψ_limit [IsFiniteMeasure μ] (hi : MemLp f 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (ht : Tendsto (fun n => (hg n).toLp _) atTop (𝓝 (hi.toLp _))) :
    Tendsto (fun n => ∫ z, ψ (g n z) ∂μ) atTop (𝓝 (∫ z, ψ (f z) ∂μ)) := by
  have hl : LipschitzWith 1 ψ := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [Real.dist_eq] using lip x y
  have hz : ψ 0 = 0 := by simp [ψ,neg]
  let T : Lp ℝ 2 μ → Lp ℝ 2 μ := hl.compLp hz
  let u := Lp.const 2 μ (1:ℝ)
  have he {k : α → ℝ} (hk : MemLp k 2 μ) :
      ⟪u,T (hk.toLp _)⟫_ℝ = ∫ z, ψ (k z) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hl.coeFn_compLp hz (hk.toLp _),Lp.coeFn_const 2 μ (1:ℝ),
      hk.coeFn_toLp] with z h₁ h₂ h₃
    simp only [T,u,Real.inner_apply,h₁,h₂,h₃,Function.comp_apply,Function.const_apply,one_mul]
  have hc : Continuous T := hl.continuous_compLp hz
  have h := (tendsto_const_nhds (x := u)).inner (𝕜 := ℝ) ((hc.tendsto _).comp ht)
  simpa only [Function.comp_def,he] using h

theorem corr_int {b : α → ℝ} (hm : Measurable b) (hi : MemLp f 2 μ) :
    Integrable (fun z => ψ₂ (b z) * f z ^ 2) μ :=
  (sq_int hi).bdd_mul (cont₂.measurable.comp hm).aestronglyMeasurable
    (Eventually.of_forall fun z => show ‖ψ₂ (b z)‖ ≤ 6 by
      rw [Real.norm_of_nonneg (bounds _).2.1]; exact (bounds _).2.2)

theorem corr_limit {b : α → ℝ} {c : ℕ → α → ℝ}
    (hi : MemLp f 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (ht : Tendsto (fun n => (hg n).toLp _) atTop (𝓝 (hi.toLp _)))
    (hm : ∀ n, Measurable (c n)) (hc : ∀ᵐ z ∂μ, Tendsto (fun n => c n z) atTop (𝓝 (b z))) :
    Tendsto (fun n => ∫ z, ψ₂ (c n z) * (g n z)^2 ∂μ) atTop
      (𝓝 (∫ z, ψ₂ (b z) * f z^2 ∂μ)) := by
  have hb (n z) : ‖ψ₂ (c n z)‖ ≤ 6 := by
    rw [Real.norm_of_nonneg (bounds _).2.1]; exact (bounds _).2.2
  have h₁ : Tendsto (fun n => ∫ z, ψ₂ (c n z) * f z^2 ∂μ) atTop
      (𝓝 (∫ z, ψ₂ (b z) * f z^2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => 6 * f z^2)
      (fun n => (corr_int (hm n) hi).aestronglyMeasurable) ((sq_int hi).const_mul _) ?_ ?_
    · intro n
      filter_upwards [] with z
      rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hb n z) (sq_nonneg _)
    filter_upwards [hc] with z hz using ((cont₂.tendsto _).comp hz).mul_const _
  have hh := (((ht.sub_const (hi.toLp _)).norm.mul (ht.add_const (hi.toLp _)).norm).const_mul 6)
  simp only [sub_self,norm_zero,zero_mul,mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using h₁.sub hh)
    (by simpa using h₁.add hh) ?_ ?_ <;> intro n
  all_goals
    have he : |(∫ z, ψ₂ (c n z) * (g n z)^2 ∂μ) - ∫ z, ψ₂ (c n z) * f z^2 ∂μ| ≤
        6 * (‖(hg n).toLp _ - hi.toLp _‖ * ‖(hg n).toLp _ + hi.toLp _‖) := by
      rw [← integral_sub (corr_int (hm n) (hg n)) (corr_int (hm n) hi)]
      have hu := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (Eventually.of_forall fun z => norm_nonneg ((g n - f) z))
        (Eventually.of_forall fun z => norm_nonneg ((g n + f) z))
        (μ := μ) (by norm_num; exact ((hg n).sub hi).norm) (by norm_num; exact ((hg n).add hi).norm)
      simp only [Real.rpow_two,← Real.sqrt_eq_rpow,Real.norm_eq_abs,sq_abs,
        ← norm2 ((hg n).sub hi),← norm2 ((hg n).add hi),Real.sqrt_sq (norm_nonneg _)] at hu
      refine le_trans (abs_integral_le_integral_abs) (le_trans ?_ (mul_le_mul_of_nonneg_left hu
        (by norm_num : (0:ℝ) ≤ 6)))
      rw [← integral_const_mul]
      refine integral_mono (( (corr_int (hm n) (hg n)).sub (corr_int (hm n) hi)).abs)
        ((((hg n).sub hi).abs.integrable_mul ((hg n).add hi).abs).const_mul 6) ?_
      intro z
      simp only [Pi.sub_apply,Pi.add_apply,← mul_sub,sq_sub_sq,abs_mul]
      rw [mul_comm (|g n z + f z|)]
      exact mul_le_mul_of_nonneg_right (show |ψ₂ (c n z)| ≤ 6 from hb n z) (by positivity)
    linarith [(abs_le.mp he).1,(abs_le.mp he).2]

end SheTheorem.Linear.Ito
