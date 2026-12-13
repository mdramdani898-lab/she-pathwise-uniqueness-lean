module
public import SheTheorem.WeightedHeatComposition
public import SheTheorem.WeakExistence.CTemPolish

@[expose] public section
open Topology Filter MeasureTheory Set Real
open scoped NNReal BoundedContinuousFunction
noncomputable section
namespace SheTheorem.CTem

theorem weighted_point_bound (f : CTem) (μ : PositiveExponent) (x : ℝ) :
    temWeight μ x * |f x| ≤ ‖f.weighted μ‖ := by
  simpa only [Real.norm_eq_abs,weighted_apply,abs_mul,
    abs_of_pos (show 0 < temWeight μ x from exp_pos _)] using
    (f.weighted μ).norm_coe_le_norm x

theorem exponential_bound (f : CTem) (μ : PositiveExponent) (x : ℝ) :
    |f x| ≤ ‖f.weighted μ‖ * exp (μ.val * |x|) := by
  have h := f.weighted_point_bound μ x
  unfold temWeight at h
  rwa [neg_mul,exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)] at h

private theorem cont_norm (μ : PositiveExponent) :
    Continuous (fun f : CTem => ‖f.weighted μ‖) :=
  (continuous_iff_weighted.mp (continuous_id : Continuous (id : CTem → CTem)) μ).norm

/-- Domination in the scaled variable, locally uniform in the three arguments,
including at lag zero. -/
theorem continuous_heat_eval :
    Continuous (fun p : (ℝ≥0 × CTem) × ℝ => heatAverage p.1.2 p.1.1 p.2) := by
  let : TopologicalSpace.MetrizableSpace CTem := metrizable
  let μ : PositiveExponent := ⟨1,zero_lt_one⟩
  let N (p : (ℝ≥0 × CTem) × ℝ) := ‖p.1.2.weighted μ‖ * exp |p.2|
  have hN : Continuous N :=
    ((cont_norm μ).comp continuous_fst.snd).mul (continuous_exp.comp continuous_snd.abs)
  let b (p : (ℝ≥0 × CTem) × ℝ) := √(p.1.1 : ℝ)
  have hb : Continuous b := continuous_sqrt.comp (NNReal.continuous_coe.comp continuous_fst.fst)
  apply continuous_iff_continuousAt.mpr
  intro p
  let A := N p + 1
  let B := b p + 1
  have hA : 0 < A := by unfold A N; positivity
  let K (c z : ℝ) := heatKernel 1 (0-z) * exp (c*z)
  have hi : Integrable (fun z => A * (K B z + K (-B) z)) :=
    ((heatKernel_exp_tilt zero_lt_one B 0).1.add
      (heatKernel_exp_tilt zero_lt_one (-B) 0).1).const_mul A
  refine continuousAt_of_dominated
    (F := fun (q : (ℝ≥0 × CTem) × ℝ) z => heatKernel 1 z * q.1.2 (q.2 - b q * z)) ?_ ?_ hi ?_
  · filter_upwards [] with q
    exact ((continuous_heatKernel zero_lt_one).mul
      (q.1.2.toContinuousMap.continuous.comp (continuous_const.sub
        (continuous_const.mul continuous_id')))).aestronglyMeasurable
  · filter_upwards [hN.continuousAt.eventually_lt continuousAt_const (show N p < A from lt_add_one _),
        hb.continuousAt.eventually_lt continuousAt_const (show b p < B from lt_add_one _)]
      with q hn hq
    filter_upwards [] with z
    have hl : |q.2 - b q * z| ≤ |q.2| + B * |z| := by
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_of_nonneg (show 0 ≤ b q from sqrt_nonneg _)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hq.le (abs_nonneg _))
    have hz : exp (B*|z|) ≤ exp (B*z) + exp (-B*z) := by
      rcases le_total 0 z with h|h
      · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (exp_pos _).le
      · rw [abs_of_nonpos h,mul_neg,← neg_mul]; exact le_add_of_nonneg_left (exp_pos _).le
    have hf := q.1.2.exponential_bound μ (q.2 - b q*z)
    simp only [μ,one_mul] at hf
    have hf' : |q.1.2 (q.2 - b q*z)| ≤ A * (exp (B*z) + exp (-B*z)) := by
      apply (hf.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hl) (norm_nonneg _))).trans
      rw [exp_add,← mul_assoc]
      exact mul_le_mul hn.le hz (exp_pos _).le hA.le
    simp only [K,zero_sub,heatKernel_neg,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (heatKernel_nonneg _ _)]
    exact (mul_le_mul_of_nonneg_left hf' (heatKernel_nonneg _ _)).trans_eq (by ring)
  · filter_upwards [] with z
    exact (continuous_const.mul (continuous_joint_eval.comp
      (continuous_fst.snd.prodMk (continuous_snd.sub (hb.mul continuous_const))))).continuousAt

def heatBound (t : ℝ≥0) (f : CTem) (μ : PositiveExponent) :=
  2 * ‖f.weighted μ‖ * exp (μ.val ^ 2 * t / 2)

theorem heat_bound (t : ℝ≥0) (f : CTem) (μ : PositiveExponent) (x : ℝ) :
    temWeight μ x * |heatAverage f t x| ≤ heatBound t f μ := by
  rcases (show 0 ≤ (t:ℝ) from t.property).eq_or_lt with h|h
  · unfold heatBound
    rw [← h,heatAverage_zero,mul_zero,zero_div,exp_zero,mul_one]
    exact (f.weighted_point_bound μ x).trans (by linarith [norm_nonneg (f.weighted μ)])
  rw [heatAverage_eq_sub _ h]
  exact (f.heatKernel_bound h μ (f.weighted_point_bound μ) x).2

/-- Heat flow on all continuous tempered initial functions. -/
def heat (t : ℝ≥0) (f : CTem) : CTem where
  toContinuousMap := ⟨heatAverage f t,
    continuous_heat_eval.comp ((continuous_const (y := (t,f))).prodMk continuous_id')⟩
  bounded μ := ⟨heatBound t f μ,heat_bound t f μ⟩

@[simp] theorem heat_apply (t : ℝ≥0) (f : CTem) (x : ℝ) :
    heat t f x = heatAverage f t x := rfl

@[simp] theorem heat_zero (f : CTem) : heat 0 f = f := by
  ext x
  exact heatAverage_zero f x

theorem heat_add (t u : ℝ≥0) (f : CTem) : heat t (heat u f) = heat (t+u) f := by
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with h|ht
  · subst t; simp
  rcases eq_or_lt_of_le (show 0 ≤ u from bot_le) with h|hu
  · subst u; simp
  have ht' : 0 < (t:ℝ) := ht
  have hu' : 0 < (u:ℝ) := hu
  ext x
  exact WeightedConvolution.heatAverage_add_at ht' hu' f.toContinuousMap.continuous.measurable
    x (f.integrable_heatKernel (add_pos ht' hu') x)

theorem norm_heat_le {t T : ℝ≥0} (ht : t ≤ T) (f : CTem) (μ : PositiveExponent) :
    ‖(heat t f).weighted μ‖ ≤ 2 * exp (μ.val^2*T/2) * ‖f.weighted μ‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro x
  rw [Real.norm_eq_abs,weighted_apply,abs_mul,abs_of_pos (show 0 < temWeight μ x from exp_pos _)]
  refine (heat_bound t f μ x).trans ?_
  unfold heatBound
  rw [mul_right_comm 2]
  gcongr

private theorem continuous_bound (μ : PositiveExponent) :
    Continuous (fun p : ℝ≥0 × CTem => heatBound p.1 p.2 μ) :=
  (continuous_const.mul ((cont_norm μ).comp continuous_snd)).mul
    (continuous_exp.comp ((continuous_const.mul
      (NNReal.continuous_coe.comp continuous_fst)).div_const _))

private theorem tail_bound (p : ℝ≥0 × CTem) (μ : PositiveExponent) (x : ℝ) :
    let ν : PositiveExponent := ⟨μ.val / 2, half_pos μ.property⟩
    ‖(heat p.1 p.2).weighted μ x‖ ≤ temWeight ν x * heatBound p.1 p.2 ν := by
  intro ν
  have hw : temWeight μ x = temWeight ν x * temWeight ν x := by
    unfold temWeight
    rw [← exp_add]; congr 1; dsimp [ν]; ring
  rw [Real.norm_eq_abs,weighted_apply,abs_mul,abs_of_pos
    (show 0 < temWeight μ x from exp_pos _),hw,mul_assoc]
  exact mul_le_mul_of_nonneg_left (heat_bound _ _ _ _) (exp_pos _).le

/-- Lemmas 2.12 and 2.14. The half-exponent gives a uniform tail locally
in the input pair. Scaled Gaussian domination gives joint continuity on
compact spatial sets, including at zero, and compactness makes it uniform. -/
theorem continuous_heat : Continuous (fun p : ℝ≥0 × CTem => heat p.1 p.2) := by
  rw [continuous_iff_weighted]
  intro μ
  let ν : PositiveExponent := ⟨μ.val / 2,half_pos μ.property⟩
  let Y (p : ℝ≥0 × CTem) := (heat p.1 p.2).weighted μ
  have hc : Continuous (fun z : (ℝ≥0 × CTem) × ℝ => Y z.1 z.2) :=
    ((continuous_exp.comp (continuous_const.mul continuous_snd.abs))).mul continuous_heat_eval
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := heatBound p.1 p.2 ν + 1
  have hp : heatBound p.1 p.2 ν < C := lt_add_one _
  have htail : Tendsto (fun x => temWeight ν x * C) (cocompact ℝ) (𝓝 0) := by
    simpa using (temWeight_decay ν).mul_const C
  obtain ⟨K,hK,hK'⟩ := mem_cocompact.mp (htail.eventually
    (gt_mem_nhds (show 0 < ε/4 by positivity)))
  let N := {z : (ℝ≥0 × CTem) × ℝ | dist (Y z.1 z.2) (Y p z.2) < ε/2}
  have hN : IsOpen N := isOpen_lt (hc.dist ((Y p).continuous.comp continuous_snd)) continuous_const
  have hi : {p} ×ˢ K ⊆ N := by
    rintro ⟨q,x⟩ ⟨hq,_⟩
    change q = p at hq
    subst q
    exact show dist (Y p x) (Y p x) < ε/2 by rw [dist_self]; positivity
  obtain ⟨U,V,hU,_,hpu,hkv,hUV⟩ := generalized_tube_lemma isCompact_singleton hK hN hi
  filter_upwards [hU.mem_nhds (hpu (mem_singleton p)),
    (continuous_bound ν).continuousAt.eventually_lt continuousAt_const hp] with q hq hC
  refine lt_of_le_of_lt (b := ε/2) ?_ (half_lt_self hε)
  apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
  intro x
  by_cases hx : x ∈ K
  · exact le_of_lt (show dist (Y q x) (Y p x) < ε/2 from @hUV (q,x) ⟨hq,hkv hx⟩)
  have hx' : temWeight ν x * C < ε/4 := @hK' x hx
  have hsmall (z : ℝ≥0 × CTem) (hz : heatBound z.1 z.2 ν < C) :
      ‖Y z x‖ < ε/4 :=
    ((tail_bound z μ x).trans (mul_le_mul_of_nonneg_left hz.le (exp_pos _).le)).trans_lt hx'
  exact (dist_le_norm_add_norm (Y q x) (Y p x)).trans (by linarith [hsmall q hC,hsmall p hp])

theorem continuous_heat_path (f : CTem) : Continuous (fun t : ℝ≥0 => heat t f) :=
  continuous_heat.comp (continuous_id'.prodMk (continuous_const (y := f)))

theorem heat_tendsto_zero (f : CTem) : Tendsto (fun t : ℝ≥0 => heat t f) (𝓝 0) (𝓝 f) := by
  simpa only [heat_zero] using (continuous_heat_path f).tendsto 0

theorem heat_weighted_zero (f : CTem) (μ : PositiveExponent) :
    Tendsto (fun t : ℝ≥0 => ⨆ x, temWeight μ x * |heat t f x - f x|) (𝓝 0) (𝓝 0) := by
  simp_rw [← weighted_dist]
  have hw := (continuous_iff_weighted.mp (continuous_heat_path f)) μ
  simpa only [heat_zero,dist_self] using (hw.dist (continuous_const (y := f.weighted μ))).tendsto 0

end SheTheorem.CTem
