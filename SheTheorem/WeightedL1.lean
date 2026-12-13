module

public import SheTheorem.TestDomain
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
open MeasureTheory Set
open scoped NNReal
noncomputable section
namespace SheTheorem

/-- The smooth exponential weight used for stability. -/
def stabilityWeight (a x : ℝ) : ℝ := Real.exp (-a * Real.sqrt (1 + x ^ 2))

theorem stabilityWeight_pos (a x : ℝ) : 0 < stabilityWeight a x := Real.exp_pos _

theorem continuous_stabilityWeight (a : ℝ) : Continuous (stabilityWeight a) := by
  unfold stabilityWeight
  fun_prop

theorem stabilityWeight_le {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    stabilityWeight a x ≤ Real.exp (-a * |x|) := by
  have h : |x| ≤ Real.sqrt (1 + x ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs x]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ha))

theorem integrable_exp_neg_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-a * |x|)) volume := by
  have h₁ : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Iic 0) volume := by
    apply (integrableOn_exp_mul_Iic ha 0).congr_fun _ measurableSet_Iic
    intro x hx
    simp [abs_of_nonpos (show x ≤ 0 from hx)]
  have h₂ : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Ioi 0) volume := by
    apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).congr_fun _ measurableSet_Ioi
    intro x hx
    simp [abs_of_pos (show 0 < x from hx)]
  simpa only [Iic_union_Ioi,integrableOn_univ] using h₁.union h₂

/-- The real integral is used together with integrability, so its default value
outside the domain cannot imply equality. -/
def weightedL1 (a : ℝ) (f g : ℝ → ℝ) : ℝ :=
  ∫ x, stabilityWeight a x * |f x - g x|

theorem weightedL1_nonneg (a : ℝ) (f g : ℝ → ℝ) : 0 ≤ weightedL1 a f g :=
  integral_nonneg fun x => mul_nonneg (stabilityWeight_pos a x).le (abs_nonneg _)

theorem eq_of_weightedL1_zero {a : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hi : Integrable (fun x => stabilityWeight a x * |f x - g x|) volume)
    (hz : weightedL1 a f g = 0) : f = g := by
  have hne := (integral_eq_zero_iff_of_nonneg
    (fun x => mul_nonneg (stabilityWeight_pos a x).le (abs_nonneg _)) hi).mp hz
  have he := Measure.eq_of_ae_eq hne
    ((continuous_stabilityWeight a).mul (hf.sub hg).abs) continuous_const
  funext x
  have hx : stabilityWeight a x * |f x - g x| = 0 := congrFun he x
  exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left
    (stabilityWeight_pos a x).ne'))

namespace CTem

/-- Half the exponent absorbs both tempered growth bounds, leaving an
integrable exponential majorant on the entire real line. -/
theorem weightedL1_integrable {a : ℝ} (ha : 0 < a) (f g : CTem) :
    Integrable (fun x => stabilityWeight a x * |f x - g x|) volume := by
  let μ : PositiveExponent := ⟨a / 2,half_pos ha⟩
  obtain ⟨B,hB⟩ := f.bounded μ
  obtain ⟨C,hC⟩ := g.bounded μ
  have hc := (continuous_stabilityWeight a).mul
    (f.toContinuousMap.continuous.sub g.toContinuousMap.continuous).abs
  apply ((integrable_exp_neg_abs (half_pos ha)).mul_const (B+C)).mono' hc.aestronglyMeasurable
  filter_upwards [] with x
  have hμ : 0 ≤ temWeight μ x := (Real.exp_pos _).le
  have he : Real.exp (-a * |x|) = temWeight μ x * temWeight μ x := by
    unfold temWeight
    rw [← Real.exp_add]
    dsimp only [μ]
    congr 1
    ring
  simp only [Pi.mul_apply,Pi.sub_apply]
  rw [Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (stabilityWeight_pos a x).le (abs_nonneg _))]
  apply le_trans (mul_le_mul_of_nonneg_right (stabilityWeight_le ha.le x) (abs_nonneg _))
  rw [he,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hμ
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) hμ)
  rw [mul_add]
  exact add_le_add (hB x) (hC x)

theorem weightedL1_eq_zero_iff {a : ℝ} (ha : 0 < a) (f g : CTem) :
    weightedL1 a f g = 0 ↔ f = g := by
  constructor
  · intro hz
    exact CTem.ext (congrFun (eq_of_weightedL1_zero f.toContinuousMap.continuous
      g.toContinuousMap.continuous (weightedL1_integrable ha f g) hz))
  · rintro rfl
    simp [weightedL1]

end CTem

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {u v : SolutionField Ω}

/-- A different exceptional set is allowed for each observed time. -/
theorem TemperedPaths.agree_of_weightedL1_zero {ι : Type*} [Countable ι]
    (hu : TemperedPaths P u) (hv : TemperedPaths P v)
    {a : ℝ} (ha : 0 < a) (times : ι → ℝ≥0) (hd : DenseRange times)
    (hz : ∀ i, ∀ᵐ ω ∂P, weightedL1 a (u (times i) ω) (v (times i) ω) = 0) :
    PathsAgree (ae P) u v := by
  apply hu.agree_of_dense_times hv times hd
  intro i
  filter_upwards [hu,hv,hz i] with ω hf hg hω
  obtain ⟨f,_,hf⟩ := hf
  obtain ⟨g,_,hg⟩ := hg
  rw [funext (hf (times i)),funext (hg (times i))] at hω ⊢
  rw [(CTem.weightedL1_eq_zero_iff ha (f (times i)) (g (times i))).mp hω]

/-- End of the uniqueness argument once an expected weighted distance estimate
has supplied the nonpositive bound and the required integrability. -/
theorem TemperedPaths.agree_of_expected_weightedL1_nonpos
    (hu : TemperedPaths P u) (hv : TemperedPaths P v) {a : ℝ} (ha : 0 < a)
    (hi : ∀ q : ℚ, Integrable (fun ω =>
      weightedL1 a (u (q : ℝ).toNNReal ω) (v (q : ℝ).toNNReal ω)) P)
    (hz : ∀ q : ℚ, (∫ ω, weightedL1 a (u (q : ℝ).toNNReal ω)
      (v (q : ℝ).toNNReal ω) ∂P) ≤ 0) : PathsAgree (ae P) u v := by
  apply hu.agree_of_weightedL1_zero hv ha _ denseRange_ratTime
  intro q
  have hp (ω) := weightedL1_nonneg a (u (q : ℝ).toNNReal ω) (v (q : ℝ).toNNReal ω)
  exact (integral_eq_zero_iff_of_nonneg hp (hi q)).mp (le_antisymm (hz q) (integral_nonneg hp))

end SheTheorem
