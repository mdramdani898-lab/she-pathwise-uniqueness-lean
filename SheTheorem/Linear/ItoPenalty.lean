module
public import SheTheorem.Linear.PointTest
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear.Ito

def neg (z : ℝ) := max (-z) 0
def ψ (z : ℝ) := neg z ^ 3 / (1 + neg z)^2
def ψ₁ (z : ℝ) := -(neg z ^ 2 * (3 + neg z) / (1 + neg z)^3)
def ψ₂ (z : ℝ) := 6 * neg z / (1 + neg z)^4

theorem nn (z : ℝ) : 0 ≤ neg z := le_max_right _ _
theorem pos (z : ℝ) : 0 < 1 + neg z := add_pos_of_pos_of_nonneg one_pos (nn z)

private theorem patch {f : ℝ → ℝ} (z : ℝ) (hf : ∀ u ≥ 0, HasDerivAt f (deriv f u) u)
    (h0 : deriv f 0 = 0) :
    HasDerivAt (fun y => f (neg y)) (-(deriv f (neg z))) z := by
  have hl (hz : z ≤ 0) : HasDerivWithinAt (fun y => f (neg y)) (-(deriv f (neg z))) (Iic 0) z := by
    have h := (hf (-z) (neg_nonneg.mpr hz)).comp z (hasDerivAt_id' z).neg
    simp only [Function.comp_def,mul_neg,mul_one] at h
    rw [neg,max_eq_left (neg_nonneg.mpr hz)]
    exact h.hasDerivWithinAt.congr_of_mem (fun y hy => by rw [neg,max_eq_left (neg_nonneg.mpr hy)]) hz
  have hr (hz : 0 ≤ z) : HasDerivWithinAt (fun y => f (neg y)) (-(deriv f (neg z))) (Ici 0) z := by
    rw [neg,max_eq_right (neg_nonpos.mpr hz),h0,neg_zero]
    exact (hasDerivAt_const z (f 0)).hasDerivWithinAt.congr_of_mem
      (fun y hy => by rw [neg,max_eq_right (neg_nonpos.mpr hy)]) hz
  rcases lt_trichotomy z 0 with h|h|h
  · exact (hl h.le).hasDerivAt (Iic_mem_nhds h)
  · have hh := (hl h.le).union (hr h.ge)
    rwa [Iic_union_Ici,hasDerivWithinAt_univ] at hh
  exact (hr h.le).hasDerivAt (Ici_mem_nhds h)

theorem dψ (z : ℝ) : HasDerivAt ψ (ψ₁ z) z := by
  let f := fun u : ℝ => u^3 / (1+u)^2
  have h (u : ℝ) (hu : 0 ≤ u) : HasDerivAt f (u^2*(3+u)/(1+u)^3) u := by
    have hp : 0 < 1+u := by positivity
    convert ((hasDerivAt_pow 3 u).div (((hasDerivAt_id' u).const_add 1).pow 2)
      (by simp only [Pi.pow_apply]; positivity)) using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  have he : deriv f 0 = 0 := by rw [(h 0 le_rfl).deriv]; norm_num
  have hh := patch z (fun u hu => (h u hu).differentiableAt.hasDerivAt) he
  rw [(h _ (nn z)).deriv] at hh
  exact hh

theorem dψ₁ (z : ℝ) : HasDerivAt ψ₁ (ψ₂ z) z := by
  let f := fun u : ℝ => -(u^2*(3+u)/(1+u)^3)
  have h (u : ℝ) (hu : 0 ≤ u) : HasDerivAt f (-(6*u/(1+u)^4)) u := by
    have hp : 0 < 1+u := by positivity
    convert (((hasDerivAt_pow 2 u).mul ((hasDerivAt_id' u).const_add 3)).div
      (((hasDerivAt_id' u).const_add 1).pow 3) (by simp only [Pi.pow_apply]; positivity)).neg using 1
    simp only [Pi.pow_apply,Pi.mul_apply]
    field_simp
    ring
  have he : deriv f 0 = 0 := by rw [(h 0 le_rfl).deriv]; norm_num
  have hh := patch z (fun u hu => (h u hu).differentiableAt.hasDerivAt) he
  rw [(h _ (nn z)).deriv,neg_neg] at hh
  exact hh

theorem bounds (z : ℝ) : ψ₁ z ∈ Icc (-1:ℝ) 0 ∧ ψ₂ z ∈ Icc (0:ℝ) 6 := by
  have hp := pos z
  have hn := nn z
  unfold ψ₁ ψ₂
  refine ⟨⟨neg_le_neg ((div_le_iff₀ (by positivity)).mpr ?_),by simp only [neg_nonpos]; positivity⟩,
    ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩⟩
  · nlinarith
  nlinarith [pow_nonneg hn 3,pow_nonneg hn 4]

theorem eq34 (z : ℝ) : 0 ≤ z^2 * ψ₂ z ∧ z^2 * ψ₂ z ≤ 6 * ψ z := by
  refine ⟨mul_nonneg (sq_nonneg _) (bounds z).2.1,?_⟩
  have hp := pos z
  have hn := nn z
  by_cases hz : 0 ≤ z
  · simp [ψ₂,ψ,neg,max_eq_right (neg_nonpos.mpr hz)]
  have he : z^2 = neg z ^ 2 := by rw [neg,max_eq_left (neg_nonneg.mpr (le_of_not_ge hz)),neg_sq]
  rw [he,ψ₂,ψ]
  field_simp
  nlinarith [pow_nonneg hn 4,pow_nonneg hn 5]


theorem mvt {f g : ℝ → ℝ} {b : ℝ} (h : ∀ z, HasDerivAt f (g z) z)
    (x y : ℝ) (hb : ∀ z ∈ uIcc x y, |g z| ≤ b) :
    |f y - f x| ≤ b * |y-x| := by
  simp only [← Real.norm_eq_abs] at hb ⊢
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (h z).hasDerivWithinAt) hb left_mem_uIcc right_mem_uIcc

theorem lip₂ (y z : ℝ) : |ψ₂ y - ψ₂ z| ≤ 18 * |y-z| := by
  let f (u : ℝ) := 6*u/(1+u)^4
  let g (u : ℝ) := 6*(1-3*u)/(1+u)^5
  have hd (u : ℝ) (hu : 0 ≤ u) : HasDerivAt f (g u) u := by
    have hp : 0 < 1+u := by positivity
    convert (((hasDerivAt_id' u).const_mul 6).div
      (((hasDerivAt_id' u).const_add 1).pow 4) (by simp only [Pi.pow_apply]; positivity)) using 1
    simp only [Pi.pow_apply,g]
    field_simp
    ring
  have hb (u : ℝ) (hu : 0 ≤ u) : ‖g u‖ ≤ 18 := by
    unfold g
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < (1+u)^5),
      div_le_iff₀ (by positivity),abs_le]
    constructor <;> nlinarith [pow_nonneg hu 3,pow_nonneg hu 4,pow_nonneg hu 5]
  have hl := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hd u hu).hasDerivWithinAt) hb (nn z) (nn y)
  simp only [Real.norm_eq_abs] at hl
  refine hl.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  simpa only [neg,neg_sub_neg,abs_sub_comm z y] using abs_max_sub_max_le_abs (-y) (-z) 0

theorem lip₁ (y z : ℝ) : |ψ₁ y - ψ₁ z| ≤ 6 * |y-z| :=
  mvt dψ₁ z y fun u _ => by rw [abs_of_nonneg (bounds u).2.1]; exact (bounds u).2.2

theorem abs₁ (y : ℝ) : |ψ₁ y| ≤ 1 :=
  abs_le.mpr ⟨(bounds y).1.1,(bounds y).1.2.trans zero_le_one⟩

def modulus (b : ℝ) := min 12 (18*b)

theorem taylor (x y b : ℝ) (hb : |y-x| ≤ b) :
    |ψ y - ψ x - ψ₁ x * (y-x) - (1/2:ℝ) * ψ₂ x * (y-x)^2| ≤ modulus b * (y-x)^2 := by
  let f (z : ℝ) := ψ z - ψ x - ψ₁ x * (z-x) - (1/2:ℝ) * ψ₂ x * (z-x)^2
  let g (z : ℝ) := ψ₁ z - ψ₁ x - ψ₂ x * (z-x)
  have df (z) : HasDerivAt f (g z) z := by
    convert (((dψ z).sub_const (ψ x)).sub (((hasDerivAt_id' z).sub_const x).const_mul (ψ₁ x))).sub
      ((((hasDerivAt_id' z).sub_const x).pow 2).const_mul ((1/2:ℝ)*ψ₂ x)) using 1
    simp only [g]; ring
  have dg (z) : HasDerivAt g (ψ₂ z - ψ₂ x) z := by
    simpa only [g,mul_one] using!
      (((dψ₁ z).sub_const (ψ₁ x)).sub (((hasDerivAt_id' z).sub_const x).const_mul (ψ₂ x)))
  have hg (z) (hz : z ∈ uIcc x y) : |g z| ≤ modulus b * |y-x| := by
    have hw (u) (hu : u ∈ uIcc x z) : |ψ₂ u - ψ₂ x| ≤ modulus b := by
      apply le_min
      · rw [abs_le]; constructor <;> linarith [(bounds u).2.1,(bounds u).2.2,
          (bounds x).2.1,(bounds x).2.2]
      exact (lip₂ _ _).trans (mul_le_mul_of_nonneg_left
        ((abs_sub_left_of_mem_uIcc hu).trans ((abs_sub_left_of_mem_uIcc hz).trans hb)) (by norm_num))
    have he := mvt dg x z hw
    rw [show g x = 0 by simp [g],sub_zero] at he
    have h0 := (abs_nonneg _).trans hb
    exact he.trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hz) (by unfold modulus; positivity))
  have he := mvt df x y hg
  rw [show f x = 0 by simp [f],sub_zero,mul_assoc,← sq,sq_abs] at he
  exact he

theorem shift (x y z : ℝ) :
    |ψ y - ψ z - ψ₁ x * (y-z)| ≤ min 2 (6 * (|z-x| + |y-z|)) * |y-z| := by
  let f (u : ℝ) := ψ u - ψ₁ x * u
  have df (u) : HasDerivAt f (ψ₁ u - ψ₁ x) u := by
    simpa only [mul_one] using! (dψ u).sub ((hasDerivAt_id' u).const_mul (ψ₁ x))
  rw [show ψ y - ψ z - ψ₁ x * (y-z) = f y - f z by unfold f; ring]
  apply mvt df
  intro u hu
  apply le_min
  · exact (abs_sub ..).trans (by linarith [abs₁ u,abs₁ x])
  exact (lip₁ _ _).trans (mul_le_mul_of_nonneg_left
    ((abs_sub_le u z x).trans (by linarith [abs_sub_left_of_mem_uIcc hu])) (by norm_num))

end SheTheorem.Linear.Ito
