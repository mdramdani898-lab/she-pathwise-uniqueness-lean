module
public import SheTheorem.WeakExistence.PicardDriftVersion
public import SheTheorem.WeakExistence.PicardNoiseVersion

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {μ : ℝ}
    (A : Source T) (U : space P F 2 T 0 μ) (W : WhiteNoise P F) (hμ : 0 ≤ μ)

theorem weight_bound (hμ : 0 ≤ μ) (q : Site T) {v c C d D : ℝ}
    (hc : c ≤ C) (hd : 0 ≤ d) (hdD : d ≤ D)
    (hv : v^2 ≤ (Real.exp (2*μ*q.2+c) + Real.exp (-(2*μ)*q.2+c))*d) :
    weight 0 μ q * v ≤ Real.sqrt (2 * Real.exp C * D) := by
  apply Real.le_sqrt_of_sq_le
  rw [weight,neg_zero,zero_mul,zero_div,zero_sub,mul_pow]
  refine (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans ?_
  rw [← mul_assoc,mul_add,two_mul (Real.exp C)]
  refine mul_le_mul (add_le_add ?_ ?_) hdD hd (by positivity)
  · rw [sq, ← Real.exp_add, ← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left (le_abs_self q.2) hμ]
  · rw [sq, ← Real.exp_add, ← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs q.2) hμ]

theorem Source.noise_bound (q : Site T) :
    weight 0 μ q * ‖A.Y U W hμ q‖ ≤
      Real.sqrt (2 * Real.exp ((2*μ)^2*T/4) * (A.D U * (Real.sqrt T / Real.sqrt Real.pi))) := by
  have hs := (heatDomain_of_exponential_secondMoment (A.predictable U)
    (s := 0) (r := q.1.val) (P := P) bot_le q.2 (a := 2*μ) (A.D_nonneg U)
    (fun t ht => A.envelope U hμ t (ht.2.le.trans q.1.property))).2
  have ht : (q.1.val : ℝ) ≤ T := q.1.property
  have hd := A.D_nonneg U
  apply weight_bound hμ q (c := (2*μ)^2*q.1.val/4)
    (d := A.D U * (Real.sqrt q.1.val / Real.sqrt Real.pi)) (by gcongr) (by positivity) (by gcongr)
  rw [Y,noise,norm_sq_stochasticConvolution]
  rw [NNReal.coe_zero,sub_zero] at hs
  exact hs.trans_eq (by ring)

theorem Source.drift_bound (q : Site T) :
    weight 0 μ q * ‖A.deterministic U hμ q.1.property q.2‖ ≤
      Real.sqrt (2 * Real.exp ((2*μ)^2*T/2) * (A.D U * (T:ℝ)^2)) := by
  have hs := (drift_estimate (A.predictable U) (A.envelope U hμ)
    (A.D_nonneg U) q.1.property q.2).2.2
  have ht : (q.1.val : ℝ) ≤ T := q.1.property
  have hd := A.D_nonneg U
  apply weight_bound hμ q (c := (2*μ)^2*q.1.val/2)
    (d := A.D U * (q.1.val:ℝ)^2) (by gcongr) (by positivity) (by gcongr)
  rw [← (sq_integral _).2]
  refine (integral_congr_ae ?_).trans_le (hs.trans_eq ?_)
  · filter_upwards [(A.deterministic_domain U hμ q.1.property q.2).2.coeFn_toLp] with ω e
    exact congrArg (· ^ 2) e
  · unfold D; ring

theorem Source.noise_class :
    ∃ V : space P F 2 T 0 μ, ∀ q, V.val q = weight 0 μ q • A.Y U W hμ q :=
  realize_continuous _ (A.continuous_Y U W hμ) (A.adapted_Y U W hμ) (A.noise_bound U W hμ)

theorem Source.drift_class :
    ∃ V : space P F 2 T 0 μ, ∀ q,
      V.val q = weight 0 μ q • A.deterministic U hμ q.1.property q.2 :=
  realize (fun q : Site T => A.deterministic U hμ q.1.property q.2)
    (predictable_drift (A.predictable U))
    (fun q => (A.deterministic_domain U hμ q.1.property q.2).2.coeFn_toLp.symm)
    (A.drift_bound U hμ)

variable (B S : Source T)

/-- The full image, including an arbitrary fixed initial heat orbit I. -/
def update (I : space P F 2 T 0 μ) : space P F 2 T 0 μ :=
  I + ((B.drift_class U hμ).choose + (S.noise_class U W hμ).choose)

theorem update_apply (I : space P F 2 T 0 μ) (q : Site T) :
    (update U W hμ B S I).val q = I.val q + weight 0 μ q • step B S W hμ U q.1.property q.2 := by
  change I.val q + ((B.drift_class U hμ).choose.val q + (S.noise_class U W hμ).choose.val q) = _
  rw [(B.drift_class U hμ).choose_spec, (S.noise_class U W hμ).choose_spec, ← smul_add]
  rfl

end SheTheorem.Picard
