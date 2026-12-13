module
public import SheTheorem.NoiseContinuity
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem

def dyadicTime (T : ℝ≥0) (n j : ℕ) := j * (T * (1/2 : ℝ≥0)^n)

private theorem dyadic_step (T : ℝ≥0) (n j : ℕ) :
    edist (dyadicTime T n (j+1)) (dyadicTime T n j) = ↑(T * (1/2 : ℝ≥0)^n) := by
  rw [edist_dist, NNReal.dist_eq]
  simp [dyadicTime, add_mul, abs_of_nonneg]

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ≥0 m} (W : WhiteNoise P F) (D : SpatialCell) (T : ℝ≥0)

def dyadicEdge (n j : ℕ) (ω : Ω) := edist (W.cumulative D (dyadicTime T n (j+1)) ω)
    (W.cumulative D (dyadicTime T n j) ω)

def dyadicBad (n : ℕ) : Set Ω := ⋃ j : Fin (2^n),
  {ω | ((9/10 : ℝ≥0)^n : ℝ≥0) ≤ dyadicEdge W D T n j ω}

def dyadicConstant : ℝ≥0 := gaussianFourthConstant * (volume D.carrier).toNNReal^2 * T^2

theorem dyadicBad_le (n : ℕ) : P (dyadicBad W D T n) ≤
    ↑(dyadicConstant D T * (5000/6561 : ℝ≥0)^n) := by
  let b : ℝ≥0 := (9/10)^n
  have hb : b ≠ 0 := by dsimp [b]; positivity
  have hedge (j : Fin (2^n)) : P {ω | (b : ℝ≥0∞) ≤ dyadicEdge W D T n j ω} ≤
      ↑(dyadicConstant D T * (2500/6561 : ℝ≥0)^n) := by
    have hm : Measurable (dyadicEdge W D T n j) :=
      (W.measurable _).edist (W.measurable _)
    have hst : dyadicTime T n j ≤ dyadicTime T n (j.val+1) := by
      simp [dyadicTime, add_mul]
    calc
      _ ≤ P {ω | (↑b : ℝ≥0∞)^4 ≤ (dyadicEdge W D T n j ω)^4} :=
        measure_mono fun _ hh => pow_le_pow_left' hh 4
      _ ≤ _ := meas_ge_le_lintegral_div (hm.pow_const 4).aemeasurable (by simp [hb]) (by simp)
      _ = _ := by
        unfold dyadicEdge
        rw [W.cumulative_fourth D hst, dyadic_step]
        rw [← ENNReal.coe_toNNReal D.finiteVolume]
        simp only [← ENNReal.coe_pow, ← ENNReal.coe_mul]
        rw [← ENNReal.coe_div (pow_ne_zero 4 hb), ENNReal.coe_inj]
        norm_cast
        dsimp [dyadicConstant,b]
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2, mul_comm n 4, pow_mul, pow_mul]
        simp only [mul_div_assoc]
        rw [← div_pow]
        norm_num
        ring
  apply (measure_iUnion_fintype_le P _).trans
  calc
    _ ≤ ∑ _ : Fin (2^n), (↑(dyadicConstant D T * (2500/6561 : ℝ≥0)^n) : ℝ≥0∞) :=
      Finset.sum_le_sum fun j _ => hedge j
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_cast
      push_cast
      rw [← mul_left_comm, ← mul_pow]
      norm_num

theorem ae_eventually_dyadicEdges :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ j : Fin (2^n),
      dyadicEdge W D T n j ω < ↑((9/10 : ℝ≥0)^n) := by
  have hs : (∑' n, P (dyadicBad W D T n)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (tsum_le_tsum fun n => dyadicBad_le W D T n)
    simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.tsum_mul_left]
    apply ENNReal.mul_ne_top ENNReal.coe_ne_top
    apply (tsum_geometric_lt_top.mpr _).ne
    exact_mod_cast (by norm_num : (5000/6561 : ℝ≥0) < 1)
  filter_upwards [ae_eventually_notMem hs] with ω hω
  filter_upwards [hω] with n hn
  simpa [dyadicBad] using hn

theorem dyadicTime_double (n j : ℕ) : dyadicTime T (n+1) (2*j) = dyadicTime T n j := by
  unfold dyadicTime
  push_cast
  rw [pow_succ]
  ring

/-- Control an arbitrary chain of successive binary children, including the right endpoint. -/
theorem dyadic_chain {ω : Ω} {N : ℕ}
    (good : ∀ n ≥ N, ∀ j : Fin (2^n), dyadicEdge W D T n j ω < ↑((9/10 : ℝ≥0)^n))
    (j : ℕ → ℕ) (bound : ∀ k, j k ≤ 2^(N+k))
    (child : ∀ k, j (k+1) = 2*j k ∨ j (k+1) = 2*j k + 1) (k : ℕ) :
    edist (W.cumulative D (dyadicTime T (N+k) (j k)) ω)
      (W.cumulative D (dyadicTime T N (j 0)) ω) ≤
      ∑ i ∈ Finset.range k, (↑((9/10 : ℝ≥0)^(N+i+1)) : ℝ≥0∞) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_comm (∑ i ∈ Finset.range k, _) _]
    apply (edist_triangle _ (W.cumulative D (dyadicTime T (N+k) (j k)) ω) _).trans
    apply add_le_add _ ih
    rw [← dyadicTime_double T (N+k) (j k)]
    rcases child k with he | ho
    · simp [he, Nat.add_assoc]
    · rw [ho]
      have hb := bound (k+1)
      rw [ho] at hb
      exact (good (N+k+1) (by omega) ⟨2*j k, Nat.lt_of_succ_le hb⟩).le

end SheTheorem
