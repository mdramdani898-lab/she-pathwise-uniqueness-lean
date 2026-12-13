module

public import SheTheorem.Coefficients
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
open MeasureTheory Set
open scoped NNReal ContDiff Convolution
noncomputable section
namespace SheTheorem

/-- The projection π of the state variable onto [-R,R]. -/
def stateClip (R z : ℝ) := max (-R) (min z R)

theorem stateClip_lipschitz (R : ℝ) : LipschitzWith 1 (stateClip R) := by
  have h : LipschitzWith 1 (fun z : ℝ => z) :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y => by simp
  exact (h.min_const R).const_max (-R)

theorem stateClip_eq {R z : ℝ} (h : |z| ≤ R) : stateClip R z = z := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rw [stateClip, min_eq_left hu, max_eq_right hl]

theorem abs_stateClip_le {R : ℝ} (hR : 0 ≤ R) (z : ℝ) : |stateClip R z| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem abs_stateClip_le_abs {R : ℝ} (hR : 0 ≤ R) (z : ℝ) : |stateClip R z| ≤ |z| := by
  have h := (stateClip_lipschitz R).dist_le_mul z 0
  simpa only [stateClip_eq (show |(0 : ℝ)| ≤ R by simpa using hR), Real.dist_eq,
    sub_zero, NNReal.coe_one, one_mul] using h

/-- A fixed smooth probability density supported in the unit interval [-1,1]. -/
structure StateMollifier where
  density : ℝ → ℝ
  smooth : ContDiff ℝ ∞ density
  nonneg : ∀ v, 0 ≤ density v
  support : ∀ v, density v ≠ 0 → |v| ≤ 1
  mass : (∫ v, density v) = 1

namespace StateMollifier

/-- One concrete choice, normalized with respect to Lebesgue measure. -/
def standard : StateMollifier := by
  let f : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  refine ⟨f.normed volume, f.contDiff_normed, f.nonneg_normed, ?_, f.integral_normed⟩
  intro v hv
  have h : v ∈ Function.support (f.normed volume) := hv
  rw [f.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at h
  exact h.le

variable (φ : StateMollifier) {n : ℕ}

def scaled (n : ℕ) (v : ℝ) := n * φ.density (n * v)

theorem smooth_scaled (n : ℕ) : ContDiff ℝ ∞ (φ.scaled n) :=
  contDiff_const.mul (φ.smooth.comp (contDiff_const.mul contDiff_id))

theorem nonneg_scaled (n : ℕ) (v : ℝ) : 0 ≤ φ.scaled n v :=
  mul_nonneg (Nat.cast_nonneg _) (φ.nonneg _)

theorem support_scaled (hn : 0 < n) {v : ℝ} (hv : φ.scaled n v ≠ 0) :
    |v| ≤ (n : ℝ)⁻¹ := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := φ.support (n * v) (right_ne_zero_of_mul hv)
  rw [abs_mul, abs_of_pos hp, mul_comm] at h
  rw [← one_div, le_div_iff₀ hp]
  exact h

theorem compact_scaled (hn : 0 < n) : HasCompactSupport (φ.scaled n) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(n : ℝ)⁻¹) (b := (n : ℝ)⁻¹))
    (fun _ hv => abs_le.mp (φ.support_scaled hn hv))

theorem integrable_scaled (hn : 0 < n) : Integrable (φ.scaled n) volume :=
  (φ.smooth_scaled n).continuous.integrable_of_hasCompactSupport (φ.compact_scaled hn)

theorem mass_scaled (hn : 0 < n) : (∫ v, φ.scaled n v) = 1 := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold scaled
  rw [integral_const_mul, Measure.integral_comp_mul_left, φ.mass, smul_eq_mul, mul_one,
    abs_of_pos (inv_pos.mpr hp), mul_inv_cancel₀ hp.ne']

end StateMollifier

/-- The state is clipped before convolution, with time and space left unchanged. -/
def regularizeState (φ : StateMollifier) (σ : Coefficient) (n : ℕ) : Coefficient :=
  fun p => ∫ v, φ.scaled n v * σ (p.1,p.2.1,stateClip n (p.2.2 - v))

variable {b σ : Coefficient} {γ : ℝ} {T C L K a m : ℝ≥0} {n : ℕ}
    {t : ℝ≥0} (φ : StateMollifier)

theorem measurable_regularizeState (hσ : Measurable σ) (n : ℕ) :
    Measurable (regularizeState φ σ n) := by
  have hm : Measurable (fun p : (ℝ≥0 × ℝ × ℝ) × ℝ =>
      φ.scaled n p.2 * σ (p.1.1,p.1.2.1,stateClip n (p.1.2.2 - p.2))) :=
    ((φ.smooth_scaled n).continuous.measurable.comp measurable_snd).mul
      (hσ.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
        ((stateClip_lipschitz n).continuous.measurable.comp
          (measurable_fst.snd.snd.sub measurable_snd)))))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem inv_nat_le_one (hn : 0 < n) : (n : ℝ)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ n from hn))

/-- Integration against the scaled density preserves a uniform pointwise
deviation estimate. The integrability proof uses only the support of the kernel. -/
theorem StateMollifier.average_sub_le (hn : 0 < n) {f : ℝ → ℝ} (hf : Measurable f)
    {c D : ℝ} (h : ∀ v, |v| ≤ (n : ℝ)⁻¹ → |f v - c| ≤ D) :
    Integrable (fun v => φ.scaled n v * f v) volume ∧
    |(∫ v, φ.scaled n v * f v) - c| ≤ D := by
  have hb : ∀ᵐ v ∂volume, ‖φ.scaled n v * (f v - c)‖ ≤ φ.scaled n v * D := by
    refine ae_of_all _ fun v => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (φ.nonneg_scaled n v)]
    by_cases hv : φ.scaled n v = 0
    · simp [hv]
    · exact mul_le_mul_of_nonneg_left (h v (φ.support_scaled hn hv)) (φ.nonneg_scaled n v)
  have hi := (φ.integrable_scaled hn).mul_const D
  have hi' := hi.mono'
    (((φ.smooth_scaled n).continuous.measurable.mul
      (hf.sub measurable_const)).aestronglyMeasurable) hb
  have hc := (φ.integrable_scaled hn).mul_const c
  have hfi : Integrable (fun v => φ.scaled n v * f v) volume := by
    have hi'' := hi'.add hc
    simpa only [Pi.add_def, Pi.mul_apply, Pi.sub_apply, mul_sub, sub_add_cancel] using hi''
  refine ⟨hfi, ?_⟩
  have he := norm_integral_le_of_norm_le hi hb
  simp_rw [mul_sub] at he
  rwa [integral_sub hfi hc, integral_mul_const, integral_mul_const, φ.mass_scaled hn,
    one_mul, one_mul, Real.norm_eq_abs] at he

private theorem shifted_measurable (hσ : Measurable σ) (t : ℝ≥0) (x z : ℝ) (n : ℕ) :
    Measurable (fun v : ℝ => σ (t,x,stateClip n (z-v))) :=
  hσ.comp (measurable_const.prodMk (measurable_const.prodMk
    ((stateClip_lipschitz n).continuous.measurable.comp (measurable_const.sub measurable_id))))

theorem HorizonBounds.clipped_bound (h : HorizonBounds b σ γ T C L K a m)
    (ht : t ≤ T) (x z : ℝ) (n : ℕ) :
    |σ (t,x,stateClip n z)| ≤ C * (1 + (n : ℝ)) :=
  ((le_add_of_nonneg_left (abs_nonneg _)).trans (h.growth t ht x _)).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (abs_stateClip_le (Nat.cast_nonneg n) z) _)
      C.property)

/-- The first estimate of (35), uniform in the mollification index. -/
theorem HorizonBounds.regularized_growth (h : HorizonBounds b σ γ T C L K a m)
    (hσ : Measurable σ) (hn : 0 < n) (ht : t ≤ T) (x z : ℝ) :
    |regularizeState φ σ n (t,x,z)| ≤ C * (2 + |z|) := by
  have he := φ.average_sub_le hn (shifted_measurable hσ t x z n) (c := 0)
    (D := C * (2 + |z|)) (by
      intro v hv
      rw [sub_zero]
      refine ((le_add_of_nonneg_left (abs_nonneg _)).trans
        (h.growth t ht x _)).trans (mul_le_mul_of_nonneg_left ?_ C.property)
      linarith [abs_stateClip_le_abs (Nat.cast_nonneg n) (z-v), abs_sub z v,
        hv.trans (inv_nat_le_one hn)])
  simpa only [sub_zero, regularizeState] using he.2

/-- Pointwise form of (36), simultaneous for all times up to T, and for
space and state in the same compact interval. -/
theorem HorizonBounds.regularized_error (h : HorizonBounds b σ γ T C L K a m)
    (hσ : Measurable σ) (hγ : 0 ≤ γ) {R x z : ℝ} (hn : R + 1 < n)
    (ht : t ≤ T) (hx : |x| ≤ R) (hz : |z| ≤ R) :
    |regularizeState φ σ n (t,x,z) - σ (t,x,z)| ≤
      K * Real.exp (a * R) * (2 + 2 * R) ^ (m : ℝ) * (n : ℝ) ^ (-γ) := by
  have hR := (abs_nonneg z).trans hz
  have hn' : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  apply (φ.average_sub_le hn' (shifted_measurable hσ t x z n) (c := σ (t,x,z)) _).2
  intro v hv
  have hv1 := hv.trans (inv_nat_le_one hn')
  have hclip : |z-v| ≤ (n : ℝ) := by linarith [abs_sub z v]
  have hdist : |z-v-z| = |v| := by rw [sub_right_comm, sub_self, zero_sub, abs_neg]
  rw [stateClip_eq hclip]
  have hd := h.diffusion t ht x (z-v) z (by rwa [hdist])
  rw [hdist] at hd
  refine hd.trans ?_
  rw [Real.rpow_neg (Nat.cast_nonneg _), ← Real.inv_rpow (Nat.cast_nonneg _)]
  apply mul_le_mul _ (Real.rpow_le_rpow (abs_nonneg _) hv hγ) (by positivity) (by positivity)
  apply mul_le_mul _ (Real.rpow_le_rpow (by positivity) (by linarith [abs_sub z v]) m.property)
    (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx a.property)) K.property

private theorem clipped_locallyIntegrable (h : HorizonBounds b σ γ T C L K a m)
    (hσ : Measurable σ) (ht : t ≤ T) (x : ℝ) (n : ℕ) :
    LocallyIntegrable (fun w : ℝ => σ (t,x,stateClip n w)) volume := by
  have hm : Measurable (fun w : ℝ => σ (t,x,stateClip n w)) :=
    hσ.comp (measurable_const.prodMk (measurable_const.prodMk
      (stateClip_lipschitz n).continuous.measurable))
  apply (locallyIntegrable_const (C * (1 + (n : ℝ)) : ℝ)).mono hm.aestronglyMeasurable
  refine ae_of_all _ fun w => ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (h.clipped_bound ht x w n).trans (le_abs_self _)

theorem HorizonBounds.smooth_regularized (h : HorizonBounds b σ γ T C L K a m)
    (hσ : Measurable σ) (hn : 0 < n) (ht : t ≤ T) (x : ℝ) :
    ContDiff ℝ ∞ (fun z => regularizeState φ σ n (t,x,z)) := by
  exact (φ.compact_scaled hn).contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    (φ.smooth_scaled n) (clipped_locallyIntegrable h hσ ht x n)

theorem StateMollifier.integrable_deriv (hn : 0 < n) :
    Integrable (deriv (φ.scaled n)) volume :=
  ((φ.smooth_scaled n).continuous_deriv (by simp)).integrable_of_hasCompactSupport
    (φ.compact_scaled hn).deriv

/-- The second estimate of (35), by differentiating the compactly supported
factor of the convolution. No derivative of σ is needed. -/
theorem HorizonBounds.regularized_deriv_bound (h : HorizonBounds b σ γ T C L K a m)
    (hσ : Measurable σ) (hn : 0 < n) (ht : t ≤ T) (x z : ℝ) :
    |deriv (fun w => regularizeState φ σ n (t,x,w)) z| ≤
      C * (1 + (n : ℝ)) * ∫ v, |deriv (φ.scaled n) v| := by
  have hd := (φ.compact_scaled hn).hasDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    ((φ.smooth_scaled n).of_le (by simp)) (clipped_locallyIntegrable h hσ ht x n) z
  have he : deriv (fun w => regularizeState φ σ n (t,x,w)) z =
      ∫ v, deriv (φ.scaled n) v * σ (t,x,stateClip n (z - v)) := hd.deriv
  rw [he, ← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((φ.integrable_deriv hn).abs.const_mul _)
  refine ae_of_all _ fun v => ?_
  rw [Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h.clipped_bound ht x (z-v) n) (abs_nonneg _)

/-- For each positive n and finite horizon, one Lipschitz constant works
for all times in that horizon and every spatial position. -/
theorem HorizonBounds.regularized_lipschitz (h : HorizonBounds b σ γ T C L K a m)
    (hσ : Measurable σ) (hn : 0 < n) (ht : t ≤ T) (x z w : ℝ) :
    |regularizeState φ σ n (t,x,z) - regularizeState φ σ n (t,x,w)| ≤
      (C * (1 + (n : ℝ)) * ∫ v, |deriv (φ.scaled n) v|) * |z - w| := by
  have hd := (h.smooth_regularized φ hσ hn ht x).differentiable (by simp)
  simp only [← Real.norm_eq_abs]
  apply Convex.norm_image_sub_le_of_norm_deriv_le (fun v _ => hd v) _
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ w) (mem_univ z)
  intro v _
  simpa [Real.norm_eq_abs] using h.regularized_deriv_bound φ hσ hn ht x v

open Filter Topology

/-- Compact-box convergence holds for the one sequence built from the fixed
density, independent of horizon and of the constants chosen in (H). -/
theorem ConditionHAt.tendstoUniformlyOn_regularizeState (h : ConditionHAt b σ γ)
    (hσ : Measurable σ) (T : ℝ≥0) (R : ℝ) :
    TendstoUniformlyOn (regularizeState φ σ) σ atTop
      {p | p.1 ≤ T ∧ |p.2.1| ≤ R ∧ |p.2.2| ≤ R} := by
  obtain ⟨C,L,K,a,m,hb⟩ := h.2 T
  have hg : 0 < γ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3/4) h.1.1
  let D := K * Real.exp (a * R) * (2 + 2 * R) ^ (m : ℝ)
  have he : Tendsto (fun n : ℕ => D * (n : ℝ) ^ (-γ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hg).comp tendsto_natCast_atTop_atTop).const_mul D
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [he.eventually (gt_mem_nhds hε),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (R + 1))]
    with n he' hn
  rintro ⟨t,x,z⟩ ⟨ht,hx,hz⟩
  rw [dist_comm, Real.dist_eq]
  exact (hb.regularized_error φ hσ hg.le hn ht hx hz).trans_lt he'

end SheTheorem
