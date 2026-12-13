module
public import SheTheorem.WeakExistence.IncrementLags

@[expose] public section
open MeasureTheory Set Real Filter
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard
variable {s b x R μ δ u : ℝ} {T : ℝ≥0} {p q : Site T}

theorem long_nn (s : ℝ) (hδ : 0 < δ) (u : ℝ) : 0 ≤ longLag s δ u := by
  by_cases h : u ∈ Ioo 0 (s-δ)
  · rw [longLag,indicator_of_mem h]
    exact mul_nonneg hδ.le (Real.rpow_nonneg (by linarith [h.2]) _)
  simp [longLag,h]

theorem near_nn (s b u : ℝ) : 0 ≤ nearLag b s u :=
  indicator_nonneg (fun _ _ => by positivity) _

theorem near_slice (hμ : 0 ≤ μ) (hx : |q.2| ≤ R) (hu : b < u) :
    let f (y : ℝ) := K q (u,y)^2 * exp (2*μ*|y|)
    Integrable f volume ∧ (∫ y, f y) ≤ tiltCost μ R T * nearLag b q.1.val u := by
  by_cases ha : 0 < u ∧ u < (q.1.val:ℝ)
  · have ht := sub_pos.mpr ha.2
    have he := tilted_kernel hμ hx ht (t := (q.1.val:ℝ)-u) (T := T)
      ⟨le_rfl,by linarith [ha.1,show (q.1.val:ℝ) ≤ T from q.1.property]⟩
    simp only [K,powerKernel_id,convolutionKernel,ite_eq_left ha,nearLag,
      indicator_of_mem (show u ∈ Ioo b (q.1.val:ℝ) from ⟨hu,ha.2⟩)]
    exact he
  simp only [K,powerKernel_id,convolutionKernel,ite_eq_right ha,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,zero_mul,integral_zero]
  exact ⟨integrable_zero ..,mul_nonneg (tiltCost_pos ..).le (near_nn ..)⟩

theorem far_slice (hμ : 0 ≤ μ) (hx : |p.2| ≤ R)
    (ht : (p.1.val:ℝ) ≤ q.1.val) (hδ : 0 < δ)
    (hl : (q.1.val:ℝ)-p.1.val ≤ δ) (hz : |q.2-p.2| ≤ √δ)
    (hu : u ∈ Ioo 0 ((p.1.val:ℝ)-δ))
    (hi : Integrable (fun y => gap μ q p (u,y)) volume) :
    (∫ y, gap μ q p (u,y)) ≤
      (64*exp 1)^2 * tiltCost μ R T * longLag p.1.val δ u := by
  let a := (p.1.val:ℝ)-u
  have ha : δ ≤ a := by unfold a; linarith [hu.2]
  have ha0 := hδ.trans_le ha
  have haT : a ≤ T := (sub_le_self _ hu.1.le).trans p.1.property
  obtain ⟨hi',hb⟩ := tilted_kernel hμ hx ha0 (T := T) (t := 8*a)
    ⟨by linarith,by linarith⟩
  let L := 64 * exp 1 * √δ / √a
  refine (integral_mono hi (hi'.const_mul (L^2)) ?_).trans ?_
  · intro y
    have e := far_kernel hδ ha (s := (q.1.val:ℝ)-u) (sub_le_sub_right ht _)
      (by unfold a; linarith) (z := q.2-y) (w := p.2-y) (by rwa [sub_sub_sub_cancel_right])
    have hp : 0 < u ∧ u < (p.1.val:ℝ) := ⟨hu.1,by linarith [hu.2]⟩
    have hq := And.intro hu.1 (hp.2.trans_le ht)
    simp only [gap,K,powerKernel_id,convolutionKernel,ite_eq_left hp,ite_eq_left hq]
    rw [← mul_assoc (L^2),← mul_pow]
    exact mul_le_mul_of_nonneg_right (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) e 2) (exp_pos _).le
  rw [integral_const_mul,longLag,indicator_of_mem hu]
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg L)).trans_eq ?_
  have e : a ^ (-(3/2):ℝ) = a⁻¹ * (√a)⁻¹ := by
    rw [show -(3/2:ℝ) = -1 + -(1/2) by norm_num,rpow_add ha0,rpow_neg_one,
      rpow_neg ha0.le,← sqrt_eq_rpow]
  change L^2 * _ = _ * (δ * a ^ (-(3/2):ℝ))
  rw [e,show L^2 = (64*exp 1)^2 * δ / a by
    unfold L; rw [div_pow,mul_pow,sq_sqrt ha0.le,sq_sqrt hδ.le]]
  ring

end SheTheorem.Picard
