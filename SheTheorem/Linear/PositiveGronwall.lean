module
public import SheTheorem.Linear.PositiveLimits

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear.Ito
open WeightedConvolution HilbertIntegral Point


/-- Integral Gronwall for measurable nonnegative functions; the inequality
is pointwise on the open-left interval. No continuity in time is needed. -/
theorem gronwall {f : ℝ → ℝ} {s t C : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hf : IntegrableOn f (Ioc s t)) (hn : ∀ q, 0 ≤ f q)
    (h : ∀ r ∈ Ioc s t, f r ≤ C * ∫ q in Ioc s r, f q) :
    ∀ r ∈ Ioc s t, f r = 0 := by
  let k := 2*C + 1
  have hk : 0 < k := by unfold k; positivity
  let B := C * ∫ q in Ioc s t, f q
  have hb : 0 ≤ B := mul_nonneg hC (integral_nonneg hn)
  have bound (n : ℕ) : ∀ r ∈ Ioc s t, f r ≤ ((1/2:ℝ)^n * B) * exp (k*r) := by
    induction n with
    | zero =>
      intro r hr
      rw [pow_zero,one_mul]
      refine (h r hr).trans (le_trans (b := B) ?_ (le_mul_of_one_le_right hb ?_))
      · exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hf (ae_of_all _ hn)
          (ae_of_all _ fun _ hx => ⟨hx.1,hx.2.trans hr.2⟩)) hC
      exact one_le_exp_iff.mpr (mul_nonneg hk.le (hs.trans hr.1.le))
    | succ n ih =>
      intro r hr
      let A := (1/2:ℝ)^n * B
      have hA : 0 ≤ A := by unfold A; positivity
      have hi := (integrableOn_exp_mul_Iic hk r).const_mul A
      have hj : (∫ q in Ioc s r, f q) ≤ ∫ q in Iic r, A * exp (k*q) := by
        have he : Ioc s r ⊆ Iic r := fun _ hq => hq.2
        refine le_trans (b := ∫ q in Ioc s r, A * exp (k*q)) ?_
          (setIntegral_mono_set hi (ae_of_all _ fun _ => mul_nonneg hA (exp_pos _).le)
            (ae_of_all _ fun _ => @he _))
        refine integral_mono_ae (hf.mono_set (Ioc_subset_Ioc_right hr.2)) (hi.mono_measure (Measure.restrict_mono he le_rfl)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
        exact ih q ⟨hq.1,hq.2.trans hr.2⟩
      refine (h r hr).trans ((mul_le_mul_of_nonneg_left hj hC).trans ?_)
      rw [integral_const_mul,integral_exp_mul_Iic hk,pow_succ]
      change C * (A * (exp (k*r) / k)) ≤ _
      rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hk]
      have h' : (1/2:ℝ)^n * (1/2) * B = A/2 := by unfold A; ring
      rw [h']
      nlinarith only [mul_nonneg hA (exp_pos (k*r)).le,
        show C * (A * exp (k*r)) + A * exp (k*r)/2 = A/2 * exp (k*r) * k by unfold k; ring]
  intro r hr
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)).mul_const B).mul_const (exp (k*r))
  simp only [zero_mul] at ht
  exact le_antisymm (ge_of_tendsto ht (Eventually.of_forall fun n => bound n r hr)) (hn r)

end SheTheorem.Linear.Ito
