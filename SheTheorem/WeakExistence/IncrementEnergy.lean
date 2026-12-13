module
public import SheTheorem.WeakExistence.IncrementSlices

@[expose] public section
open MeasureTheory Set Real Filter
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard

variable {R μ δ : ℝ} {T : ℝ≥0} {p q : Site T}

def gapCost (μ R : ℝ) (T : ℝ≥0) := (2*(64*exp 1)^2 + 16) * tiltCost μ R T

theorem gapCost_pos (μ R : ℝ) (T : ℝ≥0) : 0 < gapCost μ R T :=
  mul_pos (by positivity) (tiltCost_pos ..)

/-- Split the old time window at s - δ. The near part includes all new
noise. If the cutoff is negative the long part is empty. -/
theorem gap_bound (hμ : 0 ≤ μ) (hp : |p.2| ≤ R) (hq : |q.2| ≤ R)
    (ht : (p.1.val:ℝ) ≤ q.1.val) (hδ : 0 < δ)
    (hl : (q.1.val:ℝ)-p.1.val ≤ δ) (hz : |q.2-p.2| ≤ √δ) :
    (∫ z, gap μ q p z) ≤ gapCost μ R T * √δ := by
  let s : ℝ := p.1.val
  let t : ℝ := q.1.val
  let b := s-δ
  let C := tiltCost μ R T
  have hc : 0 ≤ C := (tiltCost_pos ..).le
  obtain ⟨hlong,hL⟩ := longLag_int s hδ
  obtain ⟨hp',hP⟩ := nearLag_int (s := s) (b := b) hδ (sub_le_self _ hδ.le)
    (by unfold b; linarith)
  obtain ⟨hq',hQ⟩ := nearLag_int (s := t) (b := b) hδ ((sub_le_self _ hδ.le).trans ht)
    (by unfold b s t; linarith)
  have hi := gap_integrable μ q p
  rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
  rw [integral_prod _ hi]
  have ho := hlong.const_mul ((64*exp 1)^2*C)
  have hn := (hq'.add hp').const_mul (2*C)
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ b := by
    rw [ae_iff]; simp
  refine (integral_mono_ae hi.integral_prod_left (ho.add hn) ?_).trans ?_
  · filter_upwards [hi.prod_right_ae,hne] with u hu he
    simp only [Pi.add_apply]
    have h1 := mul_nonneg (show 0 ≤ (64*exp 1)^2*C by positivity) (long_nn s hδ u)
    have h2 := mul_nonneg (show 0 ≤ 2*C by positivity) (add_nonneg (near_nn t b u) (near_nn s b u))
    rcases he.lt_or_gt with h|h
    · refine le_add_of_le_of_nonneg ?_ h2
      by_cases hv : 0 < u
      · exact far_slice hμ hp ht hδ hl hz ⟨hv,h⟩ hu
      · simpa only [gap,K,delayedConvolutionKernel,ite_eq_right hv,sub_self,
          zero_pow (by decide : 2 ≠ (0:ℕ)),zero_mul,integral_zero] using h1
    refine le_add_of_nonneg_of_le h1 ?_
    obtain ⟨ia,ha⟩ := near_slice hμ hq h
    obtain ⟨ib,hb⟩ := near_slice hμ hp h
    refine (integral_mono hu ((ia.add ib).const_mul 2) ?_).trans ?_
    · intro y
      simp only [gap,Pi.add_apply,← add_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (K q (u,y) + K p (u,y))])
        (exp_pos _).le
    simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add ia ib]
    exact (mul_le_mul_of_nonneg_left (add_le_add ha hb) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by unfold C s t; ring)
  rw [integral_add' ho hn,integral_const_mul,integral_const_mul,integral_add' hq' hp']
  refine (add_le_add (mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ (64*exp 1)^2*C))
    (mul_le_mul_of_nonneg_left (add_le_add hQ hP) (by positivity : 0 ≤ 2*C))).trans_eq ?_
  unfold C gapCost
  ring

theorem gap_ordered (hμ : 0 ≤ μ) (hp : |p.2| ≤ R) (hq : |q.2| ≤ R)
    (ht : (p.1.val:ℝ) ≤ q.1.val) :
    (∫ z, gap μ q p z) ≤ gapCost μ R T *
      (|q.2-p.2| + √|(q.1.val:ℝ)-p.1.val|) := by
  let d := |q.2-p.2| + √|(q.1.val:ℝ)-p.1.val|
  have hd : 0 ≤ d := by unfold d; positivity
  rcases hd.eq_or_lt with e|e
  · have hz : q.2 = p.2 := sub_eq_zero.mp (abs_eq_zero.mp (by
      unfold d at e; linarith [abs_nonneg (q.2-p.2),sqrt_nonneg |(q.1.val:ℝ)-p.1.val|]))
    have he : q.1.val = p.1.val := by
      have hh : √|(q.1.val:ℝ)-p.1.val| = 0 := by simpa [d,hz] using e.symm
      exact NNReal.eq (sub_eq_zero.mp (abs_eq_zero.mp ((sqrt_eq_zero
        (abs_nonneg _)).mp hh)))
    change _ ≤ _ * d
    simp [gap,K,hz,he,← e]
  have hh : (q.1.val:ℝ)-p.1.val ≤ d^2 := by
    refine (le_abs_self _).trans ?_
    exact (sq_sqrt (abs_nonneg _)).symm.le.trans (pow_le_pow_left₀ (sqrt_nonneg _)
      (le_add_of_nonneg_left (abs_nonneg _)) 2)
  simpa only [sqrt_sq hd] using gap_bound hμ hp hq ht (pow_pos e 2) hh
    (by rw [sqrt_sq hd]; exact le_add_of_nonneg_right (sqrt_nonneg _))

theorem gap_estimate (hμ : 0 ≤ μ) (hp : |p.2| ≤ R) (hq : |q.2| ≤ R) :
    (∫ z, gap μ q p z) ≤ gapCost μ R T *
      (|q.2-p.2| + √|(q.1.val:ℝ)-p.1.val|) := by
  rcases le_total (p.1.val:ℝ) q.1.val with ht|ht
  · exact gap_ordered hμ hp hq ht
  have he : gap μ q p = gap μ p q := by funext z; unfold gap; rw [sub_sq_comm]
  rw [he,abs_sub_comm q.2,abs_sub_comm (q.1.val:ℝ)]
  exact gap_ordered hμ hq hp ht

end SheTheorem.Picard
