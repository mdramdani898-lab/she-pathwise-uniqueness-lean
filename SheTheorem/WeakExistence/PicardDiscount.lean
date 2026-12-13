module
public import SheTheorem.WeakExistence.PicardReweight

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace SheTheorem.Picard
variable {T : ℝ≥0} {θ μ D : ℝ}

def cost (μ : ℝ) (T : ℝ≥0) :=
  2 * Real.exp ((2*μ)^2*T/2) * (1 + (2 * Real.sqrt Real.pi)⁻¹)

theorem cost_pos (μ : ℝ) (T : ℝ≥0) : 0 < cost μ T := by unfold cost; positivity

theorem ratio_bound (q : Site T) {u y g : ℝ} (hu : u ∈ Ioo 0 (q.1.val:ℝ))
    (hg : weight θ μ (T := T) (⟨u.toNNReal, by
      rw [mem_Iic, ← NNReal.coe_le_coe,Real.coe_toNNReal _ hu.1.le]
      exact hu.2.le.trans q.1.property⟩,y)^2 * g ≤ D)
    (hD : 0 ≤ D) :
    weight θ μ q ^ 2 * g ≤
      D * Real.exp (-(θ*((q.1.val:ℝ)-u))) * Real.exp (-(2*μ*|q.2|)) *
        (Real.exp (2*μ*y) + Real.exp (-(2*μ)*y)) := by
  have h : Real.exp (2*μ*|y|) ≤ Real.exp (2*μ*y) + Real.exp (-(2*μ)*y) := by
    rcases le_total 0 y with hy|hy
    · rw [abs_of_nonneg hy]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hy,mul_neg,← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  let b := Real.exp (-(θ*((q.1.val:ℝ)-u))) * Real.exp (-(2*μ*|q.2|)) * Real.exp (2*μ*|y|)
  have hh := mul_le_mul_of_nonneg_right hg (show 0 ≤ b by unfold b; positivity)
  refine le_trans (le_of_eq ?_) (hh.trans_eq (by unfold b; ring))
  unfold b weight
  rw [Real.coe_toNNReal _ hu.1.le, mul_right_comm _ g, sq, sq (Real.exp _)]
  simp only [← Real.exp_add]
  ring_nf

theorem spatial_discount (q : Site T) {v u c : ℝ} (hv : 0 < v) (ht : v ≤ T)
    (hc : 0 ≤ c) (hc' : c ≤ (1+(2*Real.sqrt Real.pi)⁻¹) *
      (1 + (Real.sqrt ((q.1.val:ℝ)-u))⁻¹))
    (hμ : 0 ≤ μ) (hD : 0 ≤ D) {g : ℝ → ℝ} (hg : Integrable g volume)
    (hb : ∀ y, g y ≤ c * heatKernel v (q.2-y) *
      (D * Real.exp (-(θ*((q.1.val:ℝ)-u))) * Real.exp (-(2*μ*|q.2|)) *
        (Real.exp (2*μ*y) + Real.exp (-(2*μ)*y)))) :
    (∫ y, g y) ≤ cost μ T * D * lag θ ((q.1.val:ℝ)-u) := by
  let E := Real.exp (-(θ*((q.1.val:ℝ)-u)))
  let w := Real.exp (-(2*μ*|q.2|))
  obtain ⟨hi,ei⟩ := heatKernel_exp_tilt hv (2*μ) q.2
  obtain ⟨hj,ej⟩ := heatKernel_exp_tilt hv (-(2*μ)) q.2
  have h := (hi.add hj).const_mul (c * D * E * w)
  refine (integral_mono hg h (fun y => (hb y).trans_eq ?_)).trans ?_
  · simp only [Pi.add_apply,E,w]; ring
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hi hj,ei,ej,neg_sq]
  let M := Real.exp ((2*μ)^2*T/2)
  have h1 : w * Real.exp (2*μ*q.2 + (2*μ)^2*v/2) ≤ M := by
    unfold w M; rw [← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left (le_abs_self q.2) hμ,
      mul_le_mul_of_nonneg_left ht (sq_nonneg (2*μ))]
  have h2 : w * Real.exp (-(2*μ)*q.2 + (2*μ)^2*v/2) ≤ M := by
    unfold w M; rw [← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs q.2) hμ,
      mul_le_mul_of_nonneg_left ht (sq_nonneg (2*μ))]
  rw [mul_assoc _ w, mul_add w]
  have hE : 0 ≤ E := (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ c * D * E)).trans ?_
  have hM : 0 ≤ M := (Real.exp_pos _).le
  unfold lag cost
  convert mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ D*E*(M+M)) using 1 <;>
    unfold E M <;> ring

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Integrate either the drift Jensen density or the stochastic isometry density.
The estimates are uniform in the terminal point, including zero time. -/
theorem discount_energy (hθ : 0 < θ) (hμ : 0 ≤ μ) (hD : 0 ≤ D)
    (q : Site T) (noise : Bool) (H : SolutionField Ω)
    (bound : ∀ p : Site T, weight θ μ p ^ 2 * (∫ ω, H p.1 ω p.2 ^ 2 ∂P) ≤ D)
    {G : Plane × Ω → ℝ} (hi : Integrable G (volume.prod P))
    (he : ∀ z ω, G (z,ω) = (if noise then convolutionKernel q.1.val q.2 z ^ 2
      else convolutionKernel q.1.val q.2 z) * H z.1.toNNReal ω z.2 ^ 2) :
    weight θ μ q ^ 2 * (∫ z, G z ∂volume.prod P) ≤ cost μ T * D * k θ := by
  let r : ℝ := q.1.val
  let g (z : Plane) := weight θ μ q ^ 2 * (∫ ω, G (z,ω) ∂P)
  have hg : Integrable g volume := hi.integral_prod_left.const_mul _
  have hr : 0 ≤ r := q.1.val.property
  obtain ⟨ha,hk⟩ := lag_bound hθ hr
  have hC := cost_pos μ T
  have hl : Integrable ((Ioo 0 r).indicator (fun u => cost μ T * D * lag θ (r-u))) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (ha.const_mul _)
  rw [integral_prod _ hi, ← integral_const_mul]
  change (∫ z, g z) ≤ _
  rw [Measure.volume_eq_prod ℝ ℝ] at hg ⊢
  rw [integral_prod _ hg]
  refine (integral_mono_ae hg.integral_prod_left hl ?_).trans ?_
  · filter_upwards [hg.prod_right_ae] with u hu
    by_cases h : u ∈ Ioo 0 r
    · rw [indicator_of_mem h]
      have hd : 0 < r - u := sub_pos.mpr h.2
      have ht : r - u ≤ T := (sub_le_self _ h.1.le).trans q.1.property
      have hv : u.toNNReal ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h.1.le]
        exact h.2.le.trans q.1.property
      have hm (y : ℝ) := ratio_bound (θ := θ) (μ := μ) (y := y)
        q h (bound (⟨u.toNNReal,hv⟩,y)) hD
      have hh : 0 < u ∧ u < (q.1.val:ℝ) := h
      have hs : 0 ≤ (Real.sqrt (r-u))⁻¹ := by positivity
      have hp : 0 ≤ (2*Real.sqrt Real.pi)⁻¹ := by positivity
      cases noise
      · refine spatial_discount q (u := u) hd ht zero_le_one ?_ hμ hD hu ?_
        · exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hp)
            (le_add_of_nonneg_right hs)
        intro y
        simp only [g,he,Bool.false_eq_true,ite_false,convolutionKernel,ite_eq_left hh,integral_const_mul]
        rw [mul_left_comm,one_mul]
        exact mul_le_mul_of_nonneg_left (hm y) (heatKernel_nonneg _ _)
      · have hh' : 0 < r-u := hd
        refine spatial_discount q (u := u) (half_pos hd) ((half_le_self hd.le).trans ht)
          (show 0 ≤ (2 * Real.sqrt (Real.pi*(r-u)))⁻¹ by positivity) ?_ hμ hD hu ?_
        · rw [Real.sqrt_mul Real.pi_pos.le,← mul_assoc,mul_inv]
          exact mul_le_mul (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_left zero_le_one)
            hs (by positivity)
        intro y
        simp only [g,he,ite_true,convolutionKernel,ite_eq_left hh, integral_const_mul]
        rw [mul_left_comm,heatKernel_sq_half hh']
        exact mul_le_mul_of_nonneg_left (hm y) (mul_nonneg (by positivity) (heatKernel_nonneg _ _))
    · rw [indicator_of_notMem h]
      have hn : ¬ (0 < u ∧ u < (q.1.val:ℝ)) := h
      simp [g,he,convolutionKernel,hn]
  · rw [integral_indicator measurableSet_Ioo,integral_const_mul]
    exact mul_le_mul_of_nonneg_left hk (by positivity)

end SheTheorem.Picard
