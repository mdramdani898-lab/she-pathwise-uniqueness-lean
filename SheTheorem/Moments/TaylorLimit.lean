module
public import SheTheorem.Moments.TaylorGrid

@[expose] public section
open MeasureTheory Set Filter Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace SheTheorem.Moments

variable {Ω : Type*} {N C : ℝ≥0 → Ω → ℝ} {K : ℝ}

def dy (T : ℝ≥0) (n i : ℕ) : ℝ≥0 := T * i / 2^n
theorem dy_zero (T n) : dy T n 0 = 0 := by simp [dy]
theorem dy_end (T n) : dy T n (2^n) = T := by
  simp [dy]
theorem dy_mono (T n) : Monotone (dy T n) := by intro i j h; unfold dy; gcongr

def osc (N : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ⨆ i : Fin (2^n), |N (dy T n (i.val+1)) ω - N (dy T n i.val) ω|

theorem osc_ge (T n ω) (i : ℕ) (hi : i < 2^n) :
    |N (dy T n (i+1)) ω - N (dy T n i) ω| ≤ osc N T n ω :=
  le_ciSup (f := fun j : Fin (2^n) => |N (dy T n (j.val+1)) ω - N (dy T n j.val) ω|)
    (Finite.bddAbove_range _) ⟨i,hi⟩

theorem osc_nn (N : ℝ≥0 → Ω → ℝ) (T n ω) : 0 ≤ osc N T n ω :=
  (abs_nonneg _).trans (osc_ge T n ω 0 (by positivity))

theorem osc_limit (T : ℝ≥0) (ω : Ω) (hc : Continuous (fun t => N t ω)) :
    Tendsto (fun n => osc N T n ω) atTop (𝓝 0) := by
  have hcomp : IsCompact (Iic T) := Icc_bot (a := T) ▸
    (isCompact_Icc (a := (⊥:ℝ≥0)) (b := T))
  have hlim : Tendsto (fun n : ℕ => (T:ℝ) / 2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (hcomp.uniformContinuousOn_of_continuous hc.continuousOn) (ε/2) (half_pos hε)
  filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (osc_nn ..)]
  refine lt_of_le_of_lt (ciSup_le fun i => ?_) (half_lt_self hε)
  have hle (j) (hj : j ≤ 2^n) : dy T n j ∈ Iic T := (dy_mono T n hj).trans_eq (dy_end ..)
  have hs : dist (dy T n (i.val+1)) (dy T n i.val) = (T:ℝ) / 2^n := by
    rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (dy_mono T n (Nat.le_succ i.val))))]
    simp only [dy,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_natCast,
      NNReal.coe_ofNat,Nat.cast_succ,NNReal.coe_add,NNReal.coe_one]
    ring
  simpa only [Real.dist_eq] using (hd _ (hle _ i.isLt) _ (hle _ i.isLt.le) (hs.trans_lt hn)).le

variable {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}
namespace Pair
variable (h : Pair F P N C K)
include h

omit [IsProbabilityMeasure P] in
theorem osc_le (T n ω) : osc N T n ω ≤ K+K :=
  ciSup_le fun _ => (abs_sub ..).trans (add_le_add (h.bound ..) (h.bound ..))

theorem bo (T n) : B P (osc N T n) := by
  have hm (s) : Measurable (N s) := (h.mart.1 s).measurable.mono (F.le s) le_rfl
  have ho : Measurable (osc N T n) := by
    unfold osc
    apply Measurable.iSup
    intro i
    exact continuous_abs.measurable.comp ((hm (dy T n (i.val+1))).sub (hm (dy T n i.val)))
  apply MemLp.of_bound ho.aestronglyMeasurable (K+K)
  exact Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (osc_nn ..)]; exact h.osc_le ..

theorem osc_L2 (T : ℝ≥0) :
    Tendsto (fun n => ∫ ω, osc N T n ω ^ 2 ∂P) atTop (𝓝 0) := by
  rw [← integral_zero Ω ℝ (μ := P)]
  refine tendsto_integral_of_dominated_convergence (fun _ => (K+K)^2)
    (fun n => ((h.bo T n).pow 2).int.aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (osc_nn ..) (h.osc_le ..) _
  filter_upwards with ω
  simpa using (osc_limit T ω (h.cont ω)).pow 2

theorem error_limit (T : ℝ≥0) :
    Tendsto (fun n => ∫ ω, errorSum N (dy T n) (2^n) ω ∂P) atTop (𝓝 0) := by
  obtain ⟨D,hD,hd⟩ := rem10_bound K
  have hr := ((h.osc_L2 T).sqrt.mul_const (√(4*K^2+8*K^3))).const_mul D
  simp only [Real.sqrt_zero,zero_mul,mul_zero] at hr
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [dist_zero_right]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hr
  have ho := h.bo T n
  have hq := h.bq (dy T n) (2^n)
  have hnn (ω) : 0 ≤ quad N (dy T n) (2^n) ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun ω => osc_nn N T n ω) (Eventually.of_forall hnn)
    (MemLp.mono_exponent ho le_top) (MemLp.mono_exponent hq le_top)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at he
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (h.be (dy T n) (2^n)).int.norm ((ho.mul hq).scale D).int ?_).trans ?_
  · intro ω
    simp only [Real.norm_eq_abs]
    unfold errorSum quad
    rw [← mul_assoc,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i hi => ?_)
    exact (hd _ _ (h.bound ..) (h.bound ..)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (osc_ge T n ω i (Finset.mem_range.mp hi)) hD) (sq_nonneg _))
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (h.quad_bound (dy_mono T n) (dy_zero T n) (2^n))) (Real.sqrt_nonneg _))) hD

/-- The expectation form of the degree-ten Itô calculation, in terms of
left-endpoint Stieltjes sums. No stochastic integral of a power is required. -/
theorem ito10_limit (T : ℝ≥0) :
    Tendsto (fun n => 45 * ∫ ω, weightedSum N C (dy T n) (2^n) ω ∂P)
      atTop (𝓝 (∫ ω, N T ω ^ 10 ∂P)) := by
  have he := (h.error_limit T).const_sub (∫ ω, N T ω ^ 10 ∂P)
  simpa only [h.taylor_grid (dy_mono T _) (dy_zero T _),dy_end,sub_sub_cancel,sub_zero] using he

theorem bm (T : ℝ≥0) : B P (maximal N T) := by
  apply MemLp.of_bound (maximal_meas h.mart T).aestronglyMeasurable K
  filter_upwards with ω
  obtain ⟨r,_,e,_⟩ := attained h.cont ω T
  simpa only [Real.norm_eq_abs,e,abs_abs] using (h.bound r ω : |N r ω| ≤ K)

theorem ito10_le (T : ℝ≥0) :
    (∫ ω, N T ω ^ 10 ∂P) ≤ 45 * ∫ ω, maximal N T ω ^ 8 * C T ω ∂P := by
  apply le_of_tendsto (h.ito10_limit T)
  filter_upwards with n
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply integral_mono_ae (h.bw _ _).int (((h.bm _).pow 8).mul (h.bc _)).int
  filter_upwards [h.energy] with ω he
  obtain ⟨_,_,_,hm⟩ := attained h.cont ω T
  have ee : (∑ i ∈ Finset.range (2^n), (C (dy T n (i+1)) ω - C (dy T n i) ω)) =
      C T ω := by
    rw [Finset.sum_range_sub (fun i => C (dy T n i) ω)]
    simp [dy_zero,dy_end,h.zero]
  calc
    _ ≤ ∑ i ∈ Finset.range (2^n), maximal N T ω ^ 8 *
        (C (dy T n (i+1)) ω - C (dy T n i) ω) := by
      apply Finset.sum_le_sum
      intro i hi
      have hb := hm _ ((dy_mono T n (Finset.mem_range.mp hi).le).trans_eq (dy_end T n))
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (he.1 (dy_mono T n (Nat.le_succ i))))
      simpa only [Even.pow_abs (by decide : Even 8)] using pow_le_pow_left₀ (abs_nonneg _) hb 8
    _ = _ := by rw [← Finset.mul_sum,ee]

end Pair
end SheTheorem.Moments
