module
public import SheTheorem.KernelDomination

@[expose] public section
open MeasureTheory Set Real
noncomputable section
namespace SheTheorem.Picard

variable {a s w z δ : ℝ}

/-- Gaussian enlargement on a parabolic neighborhood. -/
theorem enlarged (ha : 0 < a) (hs : s ∈ Icc a (2*a)) (hw : |z-w| ≤ √a) :
    (z^2/a + 1) * heatKernel s z ≤ 32 * exp 1 * heatKernel (8*a) w := by
  have hs0 := ha.trans_le hs.1
  have hw2 : (z-w)^2 ≤ a := by
    simpa only [sq_abs,sq_sqrt ha.le] using pow_le_pow_left₀ (abs_nonneg _) hw 2
  have hv : z^2/a + 1 ≤ 8 * exp (z^2/(8*a)) := by
    have e : z^2/a = 8*(z^2/(8*a)) := by ring
    rw [e]; linarith only [add_one_le_exp (z^2/(8*a))]
  have hr : (√(2*π*s))⁻¹ ≤ 4 * (√(2*π*(8*a)))⁻¹ := by
    rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hs.1 pi_pos.le, mul_pos pi_pos ha]
  have he : z^2/(8*a) + -(z^2)/(2*s) ≤ 1 + -(w^2)/(2*(8*a)) := by
    have e := div_le_div_of_nonneg_left (sq_nonneg z) (by positivity : 0 < 2*s)
      (by linarith [hs.2] : 2*s ≤ 4*a)
    rw [neg_div,neg_div]
    refine (add_le_add le_rfl (neg_le_neg e)).trans ?_
    field_simp
    nlinarith only [hw2,sq_nonneg (2*z-w),ha]
  rw [heatKernel,heatKernel,ite_eq_left hs0,ite_eq_left (by positivity : 0 < 8*a)]
  calc
    _ ≤ (8 * exp (z^2/(8*a))) * ((4 * (√(2*π*(8*a)))⁻¹) * exp (-(z^2)/(2*s))) := by gcongr
    _ = 32 * (√(2*π*(8*a)))⁻¹ * exp (z^2/(8*a) + -(z^2)/(2*s)) := by rw [exp_add]; ring
    _ ≤ 32 * (√(2*π*(8*a)))⁻¹ * exp (1 + -(w^2)/(2*(8*a))) := by gcongr
    _ = _ := by rw [exp_add]; ring

theorem enlarged_D (ha : 0 < a) (hs : s ∈ Icc a (2*a)) (hw : |z-w| ≤ √a) :
    ‖kernelD s z‖ ≤ (32 * exp 1 * heatKernel (8*a) w) / √a := by
  have hs0 := ha.trans_le hs.1
  rw [le_div_iff₀' (by positivity),kernelD,norm_mul,norm_neg,Real.norm_eq_abs,abs_div,
    abs_of_pos hs0,Real.norm_of_nonneg (heatKernel_nonneg ..),← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (heatKernel_nonneg ..)) (enlarged ha hs hw)
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (abs_nonneg _) ha hs.1) (sqrt_nonneg _)).trans ?_
  field_simp
  nlinarith [sq_nonneg (√a - |z|),sq_sqrt ha.le,sq_abs z]

theorem enlarged_time (ha : 0 < a) (hs : s ∈ Icc a (2*a)) (w : ℝ) :
    ‖(1/2) * kernelDD s w‖ ≤ (32 * exp 1 * heatKernel (8*a) w) / a := by
  have hs0 := ha.trans_le hs.1
  rw [le_div_iff₀' ha,kernelDD,← mul_assoc,norm_mul,Real.norm_of_nonneg (heatKernel_nonneg ..),
    ← mul_assoc,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (heatKernel_nonneg ..))
    (enlarged ha hs (by simp))
  have he := norm_sub_le (w^2/s^2) (1/s)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ w^2/s^2),
    Real.norm_of_nonneg (by positivity : 0 ≤ 1/s)] at he
  have hb := he.trans (add_le_add
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ ha.le hs.1 2))
    (one_div_le_one_div_of_le ha hs.1))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 1/2))
    ha.le).trans ?_
  field_simp
  nlinarith [sq_nonneg w]

/-- Long lags: integrate the space and time derivatives over the two
segments, using the same enlarged Gaussian for the whole path. -/
theorem far_kernel (hδ : 0 < δ) (ha : δ ≤ a) (hs : a ≤ s) (ht : s-a ≤ δ)
    (hz : |z-w| ≤ √δ) :
    |heatKernel s z - heatKernel a w| ≤
      64 * exp 1 * √δ / √a * heatKernel (8*a) w := by
  have ha0 := hδ.trans_le ha
  have hu : s ∈ Icc a (2*a) := ⟨hs,by linarith⟩
  let B := 32 * exp 1 * heatKernel (8*a) w
  have hb : 0 ≤ B := mul_nonneg (by positivity) (heatKernel_nonneg ..)
  have hx := (convex_closedBall w (√δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := heatKernel s) (f' := kernelD s) (fun x _ => (hasDerivAt_heatKernel
      (ha0.trans_le hs) x).hasDerivWithinAt)
    (fun x h => enlarged_D ha0 hu (w := w) (by
      rw [Metric.mem_closedBall,Real.dist_eq] at h; exact h.trans (sqrt_le_sqrt ha)))
    (Metric.mem_closedBall_self (sqrt_nonneg _))
    (show z ∈ Metric.closedBall w (√δ) by rwa [Metric.mem_closedBall,Real.dist_eq])
  have hy := (convex_Icc a s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => heatKernel t w) (f' := fun t => 1/2 * kernelDD t w)
    (fun t (h : t ∈ Icc a s) => (hasDerivAt_heatKernel_time (ha0.trans_le h.1) w).hasDerivWithinAt)
    (fun t (h : t ∈ Icc a s) => enlarged_time ha0 ⟨h.1,h.2.trans hu.2⟩ w)
    (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs)
  simp only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs)] at hx hy
  have hd : δ ≤ √δ * √a := by
    simpa only [Real.mul_self_sqrt hδ.le] using
      mul_le_mul_of_nonneg_left (sqrt_le_sqrt ha) (sqrt_nonneg δ)
  refine (abs_sub_le _ (heatKernel s w) _).trans
    ((add_le_add (hx.trans (mul_le_mul_of_nonneg_left hz (by positivity)))
      (hy.trans (mul_le_mul_of_nonneg_left (ht.trans hd) (by positivity)))).trans_eq ?_)
  field_simp
  ring_nf; rw [sq_sqrt ha0.le]; ring

end SheTheorem.Picard
