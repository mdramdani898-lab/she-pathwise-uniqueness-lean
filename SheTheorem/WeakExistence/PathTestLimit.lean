module
public import SheTheorem.WeakExistence.MildCoupling
public import SheTheorem.WalshWindowEnergy

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw
open Picard
variable {b σ : Coefficient} {γ : ℝ} {k : ℕ → ℕ} {φ : StateMollifier}
    {p : ℕ → FieldPath} {v : FieldPath} {T : ℝ≥0}

theorem value_limit (hp : Tendsto p atTop (𝓝 v)) (s : ℝ≥0) (x : ℝ) :
    Tendsto (fun n => p n s x) atTop (𝓝 (v s x)) :=
  ((CTem.continuous_joint_eval.comp ((continuous_eval_const s).prodMk
    (continuous_const (y:=x)))).tendsto v).comp hp

theorem drift_limit (h : ConditionHAt b σ γ) {z : ℕ → ℝ} {w : ℝ}
    (hz : Tendsto z atTop (𝓝 w)) (s : ℝ≥0) (x : ℝ) :
    Tendsto (fun n => b (s,x,z n)) atTop (𝓝 (b (s,x,w))) := by
  obtain ⟨C,L,K,a,r,H⟩ := h.2 s
  have he : Tendsto (fun n => |z n - w|) atTop (𝓝 0) := by
    simpa using (hz.sub_const w).abs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun n => H.drift s le_rfl x (z n) w)
    (by simpa using he.const_mul (L:ℝ))

theorem diffusion_limit (h : ConditionHAt b σ γ) (hs : Measurable σ)
    (φ : StateMollifier) (hk : Tendsto k atTop atTop) {z : ℕ → ℝ} {w : ℝ}
    (hz : Tendsto z atTop (𝓝 w)) (s : ℝ≥0) (x : ℝ) :
    Tendsto (fun n => regularizeState φ σ (k n) (s,x,z n)) atTop (𝓝 (σ (s,x,w))) := by
  obtain ⟨C,L,K,a,r,H⟩ := h.2 s
  have hg : 0 < γ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3/4) h.1.1
  have he : Tendsto (fun n => |z n - w|) atTop (𝓝 0) := by
    simpa using (hz.sub_const w).abs
  have hσ : Tendsto (fun n => σ (s,x,z n)) atTop (𝓝 (σ (s,x,w))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hu := (((hz.abs.const_add 1).add_const |w|).rpow_const (Or.inr r.coe_nonneg)).const_mul
      (K * Real.exp (a * |x|))
    have ht := hu.mul (he.rpow_const (Or.inr hg.le))
    rw [Real.zero_rpow hg.ne',mul_zero] at ht
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
    filter_upwards [he.eventually (gt_mem_nhds zero_lt_one)] with n hn
    rw [Real.norm_eq_abs]
    exact H.diffusion s le_rfl x (z n) w hn.le
  let R := max |x| (|w| + 1)
  have hR := hz.abs.eventually (gt_mem_nhds (show |w| < R from
    lt_of_lt_of_le (lt_add_one _) (le_max_right ..)))
  have hsub : Tendsto (fun n => regularizeState φ σ (k n) (s,x,z n) - σ (s,x,z n))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hR,hk.eventually (Metric.tendstoUniformlyOn_iff.mp
      (h.tendstoUniformlyOn_regularizeState φ hs s R) ε hε)] with n hn hn'
    rw [dist_zero_right,← dist_eq_norm,dist_comm]
    exact hn' _ ⟨le_rfl,le_max_left ..,hn.le⟩
  simpa only [sub_add_cancel,zero_add] using hsub.add hσ

theorem path_bound (hp : Tendsto p atTop (𝓝 v)) (T : ℝ≥0) {K : Set ℝ} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n s, s ≤ T → ∀ x ∈ K, |p n s x| ≤ B := by
  have hc : Continuous (fun q : FieldPath × ℝ≥0 × ℝ => q.1 q.2.1 q.2.2) :=
    CTem.continuous_joint_eval.comp ((continuous_fst.eval continuous_snd.fst).prodMk continuous_snd.snd)
  have hk := hp.isCompact_insert_range.prod ((isCompact_Icc (a:=(0:ℝ≥0)) (b:=T)).prod hK)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|B|,abs_nonneg _,fun n s hs x hx => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hB (p n,s,x) ⟨mem_insert_of_mem _ (mem_range_self n),⟨bot_le,hs⟩,hx⟩).trans (le_abs_self _)

def accum (g : ℝ × ℝ → ℝ) (T : ℝ≥0) := ∫ s in Ioc (0:ℝ) T, ∫ x, g (s,x)

/-- Two successive dominated convergence arguments on a finite time window.
The bound can depend on the entire convergent sequence of paths. -/
theorem accum_limit {G : ℕ → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ} {D : ℝ → ℝ}
    (hm : ∀ n, Measurable (G n)) (hd : Integrable D volume)
    (hb : ∀ n s, s.toNNReal ≤ T → ∀ x, ‖G n (s,x)‖ ≤ D x)
    (ht : ∀ s x, Tendsto (fun n => G n (s,x)) atTop (𝓝 (g (s,x)))) :
    Tendsto (fun n => accum (G n) T) atTop (𝓝 (accum g T)) := by
  unfold accum
  refine tendsto_integral_of_dominated_convergence (fun _ => ∫ x, D x)
    (fun n => (hm n).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    (integrableOn_const measure_Ioc_lt_top.ne) ?_ ?_
  · exact fun n => (ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
      norm_integral_le_of_norm_le hd (ae_of_all _ (hb n s (Real.toNNReal_le_iff_le_coe.mpr hs.2)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact tendsto_integral_of_dominated_convergence D
      (fun n => ((hm n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      hd (fun n => ae_of_all _ (hb n s (Real.toNNReal_le_iff_le_coe.mpr hs.2)))
      (ae_of_all _ (ht s))

end SheTheorem.JointLaw
