module
public import SheTheorem.Linear.LinearEstimate

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear
open WeightedConvolution

namespace Abel

variable {f : ℝ → ℝ} {s r M : ℝ}

theorem triangle (hi : IntegrableOn f (Ioo s r)) (hn : ∀ x, 0 ≤ f x) :
    (∫ q in Ioo s r, f q)^2 ≤
      2 * ∫ q in Ioo s r, f q * ∫ v in Ico q r, f v := by
  let μ := (volume : Measure ℝ).restrict (Ioo s r)
  let g (z : ℝ × ℝ) := f z.1 * f z.2
  let d := {z : ℝ × ℝ | z.1 ≤ z.2}
  let k := d.indicator g
  have hg : Integrable g (μ.prod μ) := hi.integrable.mul_prod hi.integrable
  have hk : Integrable k (μ.prod μ) := hg.indicator (measurableSet_le measurable_fst measurable_snd)
  have he : (∫ z, g z ∂μ.prod μ) ≤ 2 * ∫ z, k z ∂μ.prod μ := by
    have hv : Integrable (k ∘ Prod.swap) (μ.prod μ) := hk.swap
    have heq : (∫ z, k (Prod.swap z) ∂μ.prod μ) = ∫ z, k z ∂μ.prod μ :=
      Measure.measurePreserving_swap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding k
    rw [two_mul]
    nth_rw 2 [← heq]
    refine (integral_mono hg (hk.add hv) ?_).trans_eq (integral_add hk hv)
    rintro ⟨x,y⟩
    change f x * f y ≤ k (x,y) + k (y,x)
    have hn' (p : ℝ × ℝ) : 0 ≤ k p := indicator_nonneg (fun _ _ => mul_nonneg (hn _) (hn _)) _
    rcases le_total x y with h|h
    · refine le_add_of_le_of_nonneg ?_ (hn' _)
      rw [show k (x,y) = g (x,y) from indicator_of_mem h g]
    · refine le_add_of_nonneg_of_le (hn' _) ?_
      rw [show k (y,x) = g (y,x) from indicator_of_mem h g]
      exact (mul_comm _ _).le
  rw [integral_prod _ hg,integral_prod _ hk] at he
  simp only [g,integral_const_mul,integral_mul_const] at he
  rw [sq]
  refine he.trans_eq ?_
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
  have hs : Ioo s r ∩ Ici q = Ico q r := by
    ext v
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hq.1.trans_le h.1,h.2⟩,h.1⟩⟩
  have hk' : (fun v => k (q,v)) = (Ici q).indicator (fun v => f q * f v) := by
    funext v; by_cases hv : q ≤ v <;> simp [k,d,g,hv]
  unfold μ
  rw [hk',integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
    inter_comm,hs,integral_const_mul]

def term (r : ℝ) (f : ℝ → ℝ) (q : ℝ) := (√(r-q))⁻¹ * f q

theorem term_int (hs : s ≤ r) (hm : Measurable f) (hn : ∀ q, 0 ≤ f q)
    (hb : ∀ q ∈ Ioo s r, f q ≤ M) : IntegrableOn (term r f) (Ioo s r) := by
  refine ((invSqrt_lag_interval hs le_rfl).1.mul_const M).mono' (by unfold term; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
  rw [term,Real.norm_of_nonneg (mul_nonneg (by positivity) (hn _))]
  exact mul_le_mul_of_nonneg_left (hb q hq) (by positivity)

theorem bound (hs : s ≤ r) (hm : Measurable f) (hn : ∀ q, 0 ≤ f q)
    (hi : IntegrableOn f (Ioo s r)) (hb : ∀ q ∈ Ioo s r, f q ≤ M) :
    (∫ q in Ioo s r, term r f q)^2 ≤ 4 * M * ∫ q in Ioo s r, f q := by
  have hg := term_int hs hm hn hb
  have hp (q) : 0 ≤ term r f q := mul_nonneg (by positivity) (hn _)
  refine (triangle hg hp).trans ?_
  have hle (q) (hq : q ∈ Ioo s r) :
      term r f q * (∫ v in Ico q r, term r f v) ≤ (2*M) * f q := by
    have ht : (∫ v in Ico q r, term r f v) ≤ 2*√(r-q)*M := by
      rw [← restrict_Ioo_eq_restrict_Ico]
      obtain ⟨hk,he⟩ := invSqrt_lag_interval hq.2.le le_rfl
      have hh := hg.mono_set (Ioo_subset_Ioo hq.1.le le_rfl)
      refine le_trans (integral_mono_ae hh (hk.mul_const M) ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        exact mul_le_mul_of_nonneg_left (hb v ⟨hq.1.trans hv.1,hv.2⟩) (by positivity)
      rw [integral_mul_const,he,sub_self,Real.sqrt_zero,sub_zero]
    refine (mul_le_mul_of_nonneg_left ht (hp _)).trans_eq ?_
    have hx := Real.sqrt_pos.mpr (sub_pos.mpr hq.2)
    unfold term; field_simp
  have he : 4*M*(∫ q in Ioo s r, f q) = 2*(∫ q in Ioo s r, 2*M*f q) := by
    rw [integral_const_mul]; ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hm' : Measurable (fun q => ∫ v in Ico q r, term r f v) := by
    have h : Measurable (fun p : ℝ × ℝ => if p.1 ≤ p.2 ∧ p.2 < r then term r f p.2 else 0) :=
      Measurable.ite ((measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const)) (by unfold term; fun_prop) measurable_const
    convert h.stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable using 1
    funext q; rw [← integral_indicator measurableSet_Ico]
    apply integral_congr_ae
    filter_upwards [] with v
    by_cases hv : q ≤ v ∧ v < r <;> simp [indicator, hv]
  have hi' := hi.const_mul (2*M)
  refine integral_mono_ae (hi'.mono' ((show Measurable (term r f) by unfold term; fun_prop).mul
    hm').aestronglyMeasurable ?_) hi' ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
    rw [Real.norm_of_nonneg (mul_nonneg (hp _) (integral_nonneg hp))]
    exact hle q hq
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq using hle q hq

end Abel
end SheTheorem.Linear
