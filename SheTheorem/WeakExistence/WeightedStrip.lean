module
public import SheTheorem.WeakExistence.GlobalFamily

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Strip

def Control (X : Plane → ℝ) (k : ℤ) (β L : ℝ) :=
  ∀ (j : ℤ) (n : ℕ) (z y : Plane), z ∈ tile k j → y ∈ tile k j → dist z y ≤ mesh n →
    dist (X z) (X y) ≤ 199 * (L * exp (β * |(j:ℝ)|)) * rate^n

def tileTail (A μ L : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (36 * ((2*|A| * exp (2*μ))/L)^10) *
    ENNReal.ofReal (∑' j : ℤ, exp (-10*μ*|(j:ℝ)|)) *
    ∑' n : ℕ, ENNReal.ofReal ratio ^ n

theorem tileTail_zero (A μ : ℝ) : Tendsto (tileTail A μ) atTop (𝓝 0) := by
  have hh := (tendsto_const_nhds (x := 2*|A| * exp (2*μ))).div_atTop
    (show Tendsto (fun r : ℝ => r) atTop atTop from tendsto_id)
  have hz := ENNReal.tendsto_ofReal ((hh.pow 10).const_mul 36)
  have hr := (tsum_geometric_lt_top.mpr (ENNReal.ofReal_lt_one.mpr ratio_lt)).ne
  unfold tileTail
  simpa using ENNReal.Tendsto.mul_const
    (ENNReal.Tendsto.mul_const hz (Or.inr (ENNReal.ofReal_ne_top
      (r:=∑' j : ℤ, exp (-10*μ*|(j:ℝ)|))))) (Or.inr hr)

private theorem sum_exp (μ : ℝ) (hp : 0 < μ) :
    Summable fun j : ℤ => exp (-10*μ*|(j:ℝ)|) := by
  have hg := summable_geometric_of_lt_one (exp_pos (-10*μ)).le
    (exp_lt_one_iff.mpr (by linarith))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> refine hg.congr fun n => ?_ <;>
    simp [← exp_nat_mul,mul_comm (n:ℝ)]

theorem version_eq {X : Plane → ℝ} (hc : Continuous X) : version X = X := by
  funext z
  have hm : Tendsto mesh atTop (𝓝 0) := by
    unfold mesh
    simpa [one_div] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num))
  have ht : Tendsto (fun n => snap n z) atTop (𝓝 z) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (hm.eventually (gt_mem_nhds hε)).mono fun n hn => (snap_dist n z).trans_lt hn
  exact ((hc.tendsto z).comp ht).limUnder_eq

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Plane → Ω → ℝ} {A μ L : ℝ}

/-- Uniform all-strip tail. Half the target weight is used in the moment estimate;
the remaining half pays for summation over all integer translates. -/
theorem weighted_tail (h : Estimate P X (cost A μ)) (hp : 0 < μ)
    (hc : ∀ ω, Continuous (fun z => X z ω)) (k : ℤ) (hl : 0 < L) :
    P {ω | ¬ Control (fun z => X z ω) k (2*μ) L} ≤ tileTail A μ L := by
  let B := 2 * |A| * exp (2*μ)
  let D := ∑' n : ℕ, ENNReal.ofReal ratio ^ n
  let E (j : ℤ) := {ω | ∃ (n : ℕ) (z y : Plane), z ∈ tile k j ∧ y ∈ tile k j ∧
    dist z y ≤ mesh n ∧ 199 * (L * exp (2*μ * |(j:ℝ)|)) * rate^n < dist (X z ω) (X y ω)}
  have he (j : ℤ) : P (E j) ≤ ENNReal.ofReal (36*(B/L)^10) *
      ENNReal.ofReal (exp (-10*μ*|(j:ℝ)|)) * D := by
    have hh := h.oscillation (show 0 < L * exp (2*μ * |(j:ℝ)|) by positivity) k j
    simp_rw [version_eq (hc _)] at hh
    refine hh.trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 2
    change 36 * (B * exp (μ * |(j:ℝ)|) / _)^10 = _
    rw [mul_div_mul_comm,← exp_sub,mul_pow,← exp_nat_mul]
    push_cast
    rw [show (10:ℝ) * (μ*|(j:ℝ)| - 2*μ*|(j:ℝ)|) = -10*μ*|(j:ℝ)| by ring]
    ring
  have hs : {ω | ¬ Control (fun z => X z ω) k (2*μ) L} ⊆ ⋃ j, E j := by
    intro ω hw
    simp only [mem_ofPred_eq,Control,not_forall,not_le,exists_prop] at hw
    exact mem_iUnion.mpr hw
  refine (measure_mono hs).trans ((measure_iUnion_le E).trans ((tsum_le_tsum he).trans_eq ?_))
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => (exp_pos _).le) (sum_exp μ hp)]
  rfl

theorem ae_control (h : Estimate P X (cost A μ)) (hp : 0 < μ)
    (hc : ∀ ω, Continuous (fun z => X z ω)) (k : ℤ) :
    ∀ᵐ ω ∂P, ∃ L : ℝ, 0 < L ∧ Control (fun z => X z ω) k (2*μ) L := by
  rw [ae_iff]
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto (tileTail_zero A μ)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  refine le_trans (measure_mono ?_) (weighted_tail h hp hc k hL)
  exact fun ω hw hy => hw ⟨L,hL,hy⟩

end SheTheorem.Strip
