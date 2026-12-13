module

public import SheTheorem.WeightedL1
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Real
noncomputable section
namespace SheTheorem

def smoothRadius (x : ℝ) := √(1 + x ^ 2)

theorem smoothRadius_sq (x : ℝ) : smoothRadius x ^ 2 = 1 + x ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem smoothRadius_ge (x : ℝ) : 1 ≤ smoothRadius x := by
  unfold smoothRadius
  exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg x])

theorem smoothRadius_pos (x : ℝ) : 0 < smoothRadius x := lt_of_lt_of_le zero_lt_one (smoothRadius_ge x)

theorem hasDerivAt_smoothRadius (x : ℝ) :
    HasDerivAt smoothRadius (x / smoothRadius x) x := by
  have h := (((hasDerivAt_id' x).pow 2).const_add (1 : ℝ)).sqrt (by dsimp; positivity)
  refine h.congr_deriv ?_
  simp [smoothRadius]
  ring

theorem hasDerivAt_radiusRatio (x : ℝ) :
    HasDerivAt (fun z => z / smoothRadius z) (1 / smoothRadius x ^ 3) x := by
  have hr := (smoothRadius_pos x).ne'
  refine ((hasDerivAt_id' x).div (hasDerivAt_smoothRadius x) hr).congr_deriv ?_
  field_simp
  nlinarith [smoothRadius_sq x]

def weightD (a x : ℝ) := stabilityWeight a x * (-a * (x / smoothRadius x))
def weightDD (a x : ℝ) :=
  stabilityWeight a x * (a ^ 2 * (x / smoothRadius x) ^ 2 - a / smoothRadius x ^ 3)

theorem hasDerivAt_stabilityWeight (a x : ℝ) :
    HasDerivAt (stabilityWeight a) (weightD a x) x :=
  ((hasDerivAt_smoothRadius x).const_mul (-a)).exp

theorem hasDerivAt_weightD (a x : ℝ) :
    HasDerivAt (weightD a) (weightDD a x) x := by
  refine ((hasDerivAt_stabilityWeight a x).mul
    ((hasDerivAt_radiusRatio x).const_mul (-a))).congr_deriv ?_
  unfold weightD weightDD
  ring

theorem abs_radiusRatio_le (x : ℝ) : |x / smoothRadius x| ≤ 1 := by
  rw [abs_div,abs_of_pos (smoothRadius_pos x),div_le_iff₀ (smoothRadius_pos x),one_mul]
  rw [← Real.sqrt_sq_eq_abs x]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)

variable {a : ℝ} (ha : 0 ≤ a)
include ha

theorem norm_stabilityWeight_le (x : ℝ) : ‖stabilityWeight a x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (stabilityWeight_pos a x)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
    (smoothRadius_pos x).le)

theorem norm_weightD_le (x : ℝ) : ‖weightD a x‖ ≤ a := by
  rw [weightD,norm_mul,norm_mul,Real.norm_eq_abs (-a),abs_neg,abs_of_nonneg ha,
    Real.norm_eq_abs (x / _)]
  simpa using mul_le_mul (norm_stabilityWeight_le ha x)
    (mul_le_mul_of_nonneg_left (abs_radiusRatio_le x) ha)
    (mul_nonneg ha (abs_nonneg _)) zero_le_one

theorem weightDD_upper (x : ℝ) : weightDD a x ≤ a ^ 2 * stabilityWeight a x := by
  rw [weightDD,mul_comm (a ^ 2) (stabilityWeight a x)]
  apply mul_le_mul_of_nonneg_left _ (stabilityWeight_pos a x).le
  have hs : (x / smoothRadius x) ^ 2 ≤ 1 := by
    simpa using (sq_le_sq.mpr (show |x / smoothRadius x| ≤ |(1 : ℝ)| by
      simpa using abs_radiusRatio_le x))
  exact (sub_le_self _ (div_nonneg ha (pow_nonneg (smoothRadius_pos x).le _))).trans
    (mul_le_of_le_one_right (sq_nonneg _) hs)

theorem norm_weightDD_le (x : ℝ) : ‖weightDD a x‖ ≤ a ^ 2 + a := by
  rw [weightDD,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_stabilityWeight_le ha x)).trans ?_
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,norm_pow,norm_pow,Real.norm_eq_abs,abs_of_nonneg ha, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_radiusRatio_le x))
  · rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg ha (pow_nonneg (smoothRadius_pos x).le _))]
    exact div_le_self ha (one_le_pow₀ (smoothRadius_ge x))

theorem deriv2_stabilityWeight_le (x : ℝ) :
    deriv (deriv (stabilityWeight a)) x ≤ a ^ 2 * stabilityWeight a x := by
  rw [show deriv (stabilityWeight a) = weightD a from
    funext fun z => (hasDerivAt_stabilityWeight a z).deriv,
    (hasDerivAt_weightD a x).deriv]
  exact weightDD_upper ha x

end SheTheorem
