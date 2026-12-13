module
public import SheTheorem.Linear.BlockError


@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear
open WeightedConvolution

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}
    {τ : Ω → WithTop ℝ≥0} {T s t r : ℝ≥0} {b σ : Coefficient} {κ : PositiveExponent}
    {n a γ : ℝ} {C L K d m₀ : ℝ≥0}


theorem expectedL1_tri (ha : 0 < a) (X Z : State P a) :
    expectedL1 X ≤ expectedL1 Z + expectedL1 (X-Z) := by
  rw [← mean_abs ha,← mean_abs ha,← mean_abs ha,← map_add]
  apply mean_mono ha
  simpa using abs_add_le Z (X-Z)

namespace Stopped
variable (U V : Stopped W b σ τ T κ n) (ha : 0 < a) (hk : 2*κ.val < a)
    (hs : s ≤ T) (ht : t ≤ T) (h : PositiveExponent) {M : ℝ}

/-- The error in (21) on an actual block, using the very same signed auxiliary solution. -/
theorem discrepancy_l1 (hst : s ≤ t) (hw : (t:ℝ)-s ≤ h.val)
    (htilt : exp (a^2*h.val/4) ≤ √π)
    (hB : Residual.Bounds P a γ T (U.residual V) M) :
    expectedL1 (U.discrepancy V ha hk hs ht h t) ≤
      2 * √((spatialMeasure a).real univ) *
        (M * Residual.scale γ h *
          ∫ q in Ioo (s:ℝ) t, Residual.energy P a (U.residual V h) q)^(1/4:ℝ) := by
  let Z := U.auxiliary V ha hk hs ht h
  let X := ((U.trial ha hk hs ht).diff (V.trial ha hk hs ht)).diff Z
  let β := (U.comparison V ha hk hs ht h).β
  have hqT (q : ℝ) (hq : q ∈ Ioo (s:ℝ) t) : q.toNNReal ≤ T :=
    Real.toNNReal_le_iff_le_coe.mpr (hq.2.le.trans (show (t:ℝ) ≤ T from ht))
  exact block_error X β (U.residual V h) ha hst h hw htilt rfl
    (fun _ hr => (U.discrepancy_bound V ha hk hs ht h hr).1) (U.pred_residual V h)
    (mul_nonneg hB.nn (Residual.scale_pos γ h).le)
    (fun q hq => hB.moment h q (hqT q hq)) (fun q hq => hB.bound h q (hqT q hq))

theorem drift_l1 (H : HorizonBounds b σ γ T C L K d m₀) (hr : r ≤ T) :
    expectedL1 (U.g ha hk r - V.g ha hk r) ≤ L * expectedL1 (U.X ha hk r - V.X ha hk r) := by
  rw [← mean_abs ha,← mean_abs ha,← smul_eq_mul,← map_smul]
  apply mean_mono ha
  apply (Lp.coeFn_le _ _).mp
  generalize hx : U.X ha hk r = X
  generalize hy : V.X ha hk r = Y
  generalize hg : U.g ha hk r = G
  generalize hf : V.g ha hk r = D
  have hu := U.reprX ha hk hr
  have hv := V.reprX ha hk hr
  have hg' := U.reprG ha hk hr
  have hf' := V.reprG ha hk hr
  rw [hx] at hu
  rw [hy] at hv
  rw [hg] at hg'
  rw [hf] at hf'
  filter_upwards [hu,hv,hg',hf',Lp.coeFn_abs (G-D), Lp.coeFn_sub G D,
    Lp.coeFn_smul (L:ℝ) |X-Y|,Lp.coeFn_abs (X-Y),Lp.coeFn_sub X Y]
    with ω hu hv hg hf h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₃,Pi.smul_apply,h₄,h₅,h₂,Pi.sub_apply,Pi.sub_apply]
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [hu,hv,hg,hf,Lp.coeFn_abs (G ω-D ω),Lp.coeFn_sub (G ω) (D ω),
    Lp.coeFn_smul (L:ℝ) |X ω-Y ω|,Lp.coeFn_abs (X ω-Y ω),Lp.coeFn_sub (X ω) (Y ω)]
    with x hu hv hg hf h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₃,Pi.smul_apply,h₄,h₅,h₂,Pi.sub_apply,Pi.sub_apply,hu,hv,hg,hf]
  exact U.stopped_drift V H hr ω x

def gap (q : ℝ) := exp (-(a^2/2*q)) * expectedL1 (U.X ha hk q.toNNReal - V.X ha hk q.toNNReal)

theorem gap_nn (q : ℝ) : 0 ≤ U.gap V ha hk q :=
  mul_nonneg (exp_pos _).le (integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _)

theorem gap_integrable (s t : ℝ≥0) :
    IntegrableOn (U.gap V ha hk) (Ioc (s:ℝ) t) := by
  let Y := fun q : ℝ => U.X ha hk q.toNNReal - V.X ha hk q.toNNReal
  have hm : StronglyMeasurable Y :=
    ((U.second.state_measurable U.predU ha hk).sub
      (V.second.state_measurable V.predU ha hk)).comp_measurable measurable_real_toNNReal
  have hm' : StronglyMeasurable (fun q => expectedL1 (Y q)) := by
    simp_rw [← mean_abs ha]
    exact (mean P ha).continuous.comp_stronglyMeasurable ((continuous_id.sup continuous_id.neg).comp_stronglyMeasurable hm)
  obtain ⟨B,hB⟩ := ((U.trial ha hk (s := 0) bot_le le_rfl).diff
    (V.trial ha hk bot_le le_rfl)).bounded
  have hy (q : ℝ) : ‖Y q‖^2 ≤ B := by
    have eq (Z : Stopped W b σ τ T κ n) :
        Z.X ha hk q.toNNReal = Z.X ha hk (min q.toNNReal T) :=
      ((Z.reprX ha hk (min_le_right q.toNNReal T)).unique
        (Z.second.state_rows Z.predU ha hk q.toNNReal).1.agrees).symm
    unfold Y
    rw [eq U,eq V]
    exact hB _ ⟨bot_le,min_le_right _ _⟩
  have he : Measurable (fun q : ℝ => exp (-(a^2/2*q))) := by fun_prop
  refine Integrable.mono' (integrable_const (√((spatialMeasure a).real univ) * √B))
    (he.stronglyMeasurable.mul hm').aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
  rw [Real.norm_of_nonneg (U.gap_nn V ha hk q)]
  have hp : 0 ≤ q := s.property.trans hq.1.le
  exact (mul_le_of_le_one_left (show 0 ≤ expectedL1 (Y q) from
    integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : 0 ≤ a^2/2*q)))).trans
      ((l1_to_l2 ha _).trans (mul_le_mul_of_nonneg_left
        (Real.le_sqrt_of_sq_le (hy q)) (sqrt_nonneg _)))

theorem gap_step (H : HorizonBounds b σ γ T C L K d m₀) (hst : s ≤ t) :
    U.gap V ha hk t ≤ U.gap V ha hk s +
      L * (∫ q in Ioc (s:ℝ) t, U.gap V ha hk q) +
        expectedL1 (U.discrepancy V ha hk hs ht h t) := by
  let Z := U.auxiliary V ha hk hs ht h
  have hz := U.auxiliary_weightedL1 V ha hk hs ht h (r := t) ⟨hst,le_rfl⟩
  rw [← expectedL1_sub (U.reprX ha hk hs) (V.reprX ha hk hs)] at hz
  let f := fun q : ℝ => exp (a^2/2*(t-q)) * expectedL1 (U.g ha hk q.toNNReal - V.g ha hk q.toNNReal)
  have hi : IntegrableOn f (Ioc (s:ℝ) t) := forcing_l1_integrable (U.comparison V ha hk hs ht h) le_rfl
  have hz' : expectedL1 (Z.state t) ≤
      exp (a^2/2*((t:ℝ)-s)) * expectedL1 (U.X ha hk s - V.X ha hk s) +
      ∫ q in Ioc (s:ℝ) t, f q := by
    refine hz.trans_eq ?_
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    have hT := (Point.clock_mem hq).2.trans ht
    unfold f
    rw [expectedL1_sub (U.reprG ha hk hT) (V.reprG ha hk hT)]
  have he (q : ℝ) : exp (-(a^2/2*t)) * exp (a^2/2*(t-q)) = exp (-(a^2/2*q)) := by
    rw [← exp_add]; congr 1; ring
  rw [gap,Real.toNNReal_coe]
  refine (mul_le_mul_of_nonneg_left ((expectedL1_tri ha _ (Z.state t)).trans
    (add_le_add_left hz' _)) (exp_pos _).le).trans ?_
  rw [mul_add,mul_add,← mul_assoc,he]
  apply add_le_add
  · apply add_le_add
    · simp [gap]
    rw [← integral_const_mul,← integral_const_mul]
    refine integral_mono_ae (hi.const_mul _) ((U.gap_integrable V ha hk s t).const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    unfold f gap
    rw [← mul_assoc,he,mul_left_comm (L:ℝ)]
    exact mul_le_mul_of_nonneg_left (U.drift_l1 V ha hk H ((Point.clock_mem hq).2.trans ht))
      (exp_pos _).le
  exact mul_le_of_le_one_left (integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

end Stopped
end SheTheorem.Linear
