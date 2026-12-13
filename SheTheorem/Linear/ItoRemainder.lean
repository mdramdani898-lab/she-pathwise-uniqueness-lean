module
public import SheTheorem.Linear.ItoStep
@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear.Ito
open Moments Point

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {N C V : ℝ≥0 → Ω → ℝ} {s t r : ℝ≥0} {a δ x : ℝ}
    {W : WhiteNoise P F} {ε : ℝ≥0} {D : Data P F s t a} {Y : Trial P F s t a}
    {hd : 0 < δ} {K : ℝ} {q : ℕ → ℝ≥0}


def weight (N : ℝ≥0 → Ω → ℝ) (s r : ℝ≥0) (n : ℕ) (ω : Ω) :=
  modulus (osc (fun u => N (s+u)) (r-s) n ω)

theorem weight_bound (N : ℝ≥0 → Ω → ℝ) (s r : ℝ≥0) (n : ℕ) (ω : Ω) :
    weight N s r n ω ∈ Icc (0:ℝ) 12 :=
  ⟨le_min (by norm_num) (mul_nonneg (by norm_num) (osc_nn ..)),min_le_left ..⟩

variable (h : Decomposition D Y W ε hd x V N)
include h

theorem weight_mem (r : ℝ≥0) (n : ℕ) : MemLp (weight N s r n) ∞ P := by
  have hm (u) := (h.mart.1 u).measurable.mono (F.le u) le_rfl
  have ho : Measurable (osc (fun u => N (s+u)) (r-s) n) := by
    unfold osc
    apply Measurable.iSup
    intro i
    exact continuous_abs.measurable.comp ((hm _).sub (hm _))
  have hw : Measurable (weight N s r n) := measurable_const.min (measurable_const.mul ho)
  apply MemLp.of_bound hw.aestronglyMeasurable 12
  filter_upwards with ω
  rw [Real.norm_of_nonneg (weight_bound _ _ _ _ ω).1]
  exact (weight_bound _ _ _ _ ω).2

variable [F.IsComplete P] [F.IsRightContinuous]

theorem rem_limit (hr : r ∈ Icc s t) :
    Tendsto (fun n => ∫ ω, sums s r (rem V N ω) n ∂P) atTop (𝓝 0) := by
  have hw : ∀ᵐ ω ∂P, Tendsto (fun n => weight N s r n ω) atTop (𝓝 0) := by
    filter_upwards with ω
    have he := osc_limit (N := fun u => N (s+u)) (r-s) ω
      ((h.continuous ω).comp (continuous_const.add continuous_id'))
    simpa only [mul_zero,min_eq_right (show (0:ℝ) ≤ 12 by norm_num)] using!
      (tendsto_const_nhds (x := (12:ℝ))).min (he.const_mul 18)
  have hl := quad_ui h (ascending s r) (l := fun n => 2^n) (finish hr.1)
    (weight_mem h r) (weight_bound N s r) hw
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [dist_zero_right]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hl
  have hi := (sums_integral hr n (fun _ _ hi hj hij => (step h hi hj hij).2.2.1)).1
  refine (norm_integral_le_integral_norm _).trans (integral_mono hi.norm
    (bpair (weight_mem h r n) (quad_int h.square_noise (grid s r n) (2^n))) ?_)
  intro ω
  dsimp only
  rw [Real.norm_eq_abs,sums,quad,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i hi => ?_)
  let u := grid s r n i
  let v := grid s r n (i+1)
  let d := N v ω - N u ω
  have ho := osc_ge (N := fun z => N (s+z)) (r-s) n ω i (Finset.mem_range.mp hi)
  have he := taylor (V u ω) (V u ω + d) (osc (fun z => N (s+z)) (r-s) n ω) (by rw [add_sub_cancel_left]; exact ho)
  rw [add_sub_cancel_left] at he
  exact he

end SheTheorem.Linear.Ito
