module

public import SheTheorem.WalshMaximal
public import Mathlib.Analysis.MeanInequalities

@[expose] public section
open MeasureTheory Set Filter Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace SheTheorem.Moments

variable {p x y : ℝ}

theorem tangent (hp : 1 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p * (y ^ (p-1) * x) ≤ x ^ p + (p-1)*y ^ p := by
  have h := Real.young_inequality_of_nonneg hx (rpow_nonneg hy (p-1))
    (Real.HolderConjugate.conjExponent hp)
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  rw [← Real.rpow_mul hy,conjExponent,show (p-1)*(p/(p-1)) = p by field_simp] at h
  rw [div_div_eq_mul_div,← add_div] at h
  rw [le_div_iff₀ hp0] at h
  linarith only [h]

theorem peak_jump (hp : 1 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (p-1)*((max x y)^p - y^p) ≤ p * (((max x y)^(p-1)-y^(p-1))*x) := by
  rcases le_total x y with h|h
  · simp [max_eq_right h]
  have he : x^(p-1) * x = x^p := by
    simpa using (Real.rpow_add_of_nonneg hx (by linarith : 0 ≤ p-1) zero_le_one).symm
  rw [max_eq_left h,sub_mul (x^(p-1)),he]
  linarith only [tangent hp hx hy]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} {T r : ℝ≥0} {K : ℝ}

def peak (X : ℝ≥0 → Ω → ℝ) (S : Finset ℝ≥0) (ω : Ω) :=
  S.fold max 0 (fun t => |X t ω|)

omit m in
@[simp] theorem peak_empty (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : peak X ∅ ω = 0 := by simp [peak]
omit m in
@[simp] theorem peak_insert (X : ℝ≥0 → Ω → ℝ) (r : ℝ≥0) (S : Finset ℝ≥0) (ω : Ω) :
    peak X (insert r S) ω = max |X r ω| (peak X S ω) := Finset.fold_insert_idem

omit m in
theorem peak_nn (X : ℝ≥0 → Ω → ℝ) (S : Finset ℝ≥0) (ω : Ω) : 0 ≤ peak X S ω := by
  induction S using Finset.induction_on <;> simp [le_max_of_le_left]

omit m in
theorem peak_le {S : Finset ℝ≥0} {ω : Ω} (hK : 0 ≤ K) (h : ∀ r ∈ S, |X r ω| ≤ K) :
    peak X S ω ≤ K := by
  induction S using Finset.induction_on with
  | empty => simpa using hK
  | @insert r S _ ih =>
    rw [peak_insert]
    exact max_le (h r (by simp)) (ih (fun t ht => h t (Finset.mem_insert_of_mem ht)))

omit m in
theorem le_peak {S : Finset ℝ≥0} (hr : r ∈ S) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    |X r ω| ≤ peak X S ω := by
  rw [← Finset.insert_eq_of_mem hr,peak_insert]
  exact le_max_left _ _

omit [IsFiniteMeasure P] in
theorem peak_meas (hm : Martingale X F P) {S : Finset ℝ≥0} (hs : ∀ r ∈ S, r ≤ T) :
    Measurable[F T] (peak X S) := by
  induction S using Finset.induction_on with
  | empty => exact measurable_const
  | @insert r S _ ih =>
    have hr := ((hm.1 r).norm.mono (F.mono (hs r (by simp)))).measurable
    have hi := ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
    simpa only [show peak X (insert r S) = _ from funext (peak_insert X r S),
      Real.norm_eq_abs] using hr.max hi

/-- A bounded, past-measurable nonnegative weight can be moved to the
terminal observation in the submartingale inequality. -/
theorem mul_terminal (hm : Martingale X F P) (hr : r ≤ T)
    {U : Ω → ℝ} (hu : Measurable[F r] U)
    (hu0 : ∀ ω, 0 ≤ U ω) (hb : ∀ᵐ ω ∂P, U ω ≤ K) :
    (∫ ω, U ω * |X r ω| ∂P) ≤ ∫ ω, U ω * |X T ω| ∂P := by
  have hi (t) : Integrable (fun ω => U ω * |X t ω|) P :=
    (hm.integrable t).abs.bdd_mul (hu.mono (F.le r) le_rfl).aestronglyMeasurable
      (hb.mono fun ω h => by rwa [Real.norm_of_nonneg (hu0 ω)])
  have he := condExp_mul_of_stronglyMeasurable_left hu.stronglyMeasurable
    (hi T) (hm.integrable T).abs
  rw [← integral_condExp (m := F r) (f := fun ω => U ω * |X T ω|) (F.le r)]
  apply integral_mono_ae (hi r) integrable_condExp
  filter_upwards [he,(abs_submartingale_of_martingale hm).2.1 r T hr] with ω hw h
  erw [hw,Pi.mul_apply]
  exact mul_le_mul_of_nonneg_left h (hu0 ω)

variable (hm : Martingale X F P) (hK : 0 ≤ K)
    (hb : ∀ᵐ ω ∂P, ∀ r ≤ T, |X r ω| ≤ K)

include hm hK hb

theorem peak_pow_bound {S : Finset ℝ≥0} (hs : ∀ r ∈ S, r ≤ T) {d : ℝ} (hd : 0 ≤ d) :
    Integrable (fun ω => peak X S ω ^ d) P ∧
    ∀ r, Integrable (fun ω => peak X S ω ^ d * |X r ω|) P := by
  have hv : AEStronglyMeasurable (fun ω => peak X S ω ^ d) P := (((peak_meas hm hs).mono (F.le T) le_rfl).pow_const d).aestronglyMeasurable
  have bd : ∀ᵐ ω ∂P, ‖peak X S ω ^ d‖ ≤ K ^ d := by
    filter_upwards [hb] with ω hw
    rw [Real.norm_of_nonneg (rpow_nonneg (peak_nn ..) _)]
    exact rpow_le_rpow (peak_nn ..) (peak_le hK (fun r hr => hw r (hs r hr))) hd
  exact ⟨Integrable.of_bound hv _ bd,fun r => (hm.integrable r).abs.bdd_mul hv bd⟩

theorem peak_mixed (hp : 1 < p) (S : Finset ℝ≥0) (hs : ∀ r ∈ S, r ≤ T) :
    (p-1) * (∫ ω, peak X S ω ^ p ∂P) ≤
      p * ∫ ω, peak X S ω ^ (p-1) * |X T ω| ∂P := by
  have h₁ := sub_pos.mpr hp
  have h₀ : 0 < p := by linarith
  induction S using Finset.induction_on_max with
  | empty => simp [Real.zero_rpow h₀.ne',Real.zero_rpow h₁.ne']
  | insert r S hlt ih =>
    have hr := hs r (by simp)
    have hs' : ∀ q ∈ S, q ≤ T := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hr' : ∀ q ∈ S, q ≤ r := fun q hq => (hlt q hq).le
    have hr'' : ∀ q ∈ insert r S, q ≤ r := by simpa using hr'
    let U (ω : Ω) := peak X (insert r S) ω ^ (p-1) - peak X S ω ^ (p-1)
    have hu : Measurable[F r] U :=
      ((peak_meas hm hr'').pow_const _).sub ((peak_meas hm hr').pow_const _)
    have hn (ω) : 0 ≤ U ω := sub_nonneg.mpr
      (rpow_le_rpow (peak_nn ..) (by rw [peak_insert]; exact le_max_right ..) h₁.le)
    have hbu : ∀ᵐ ω ∂P, U ω ≤ K^(p-1) := by
      filter_upwards [hb] with ω hw
      exact (sub_le_self _ (rpow_nonneg (peak_nn ..) _)).trans
        (rpow_le_rpow (peak_nn ..) (peak_le hK (fun q hq => hw q (hs q hq))) h₁.le)
    have huT := mul_terminal hm hr hu hn hbu
    have hi (q) : Integrable (fun ω => U ω * |X q ω|) P :=
      (hm.integrable q).abs.bdd_mul (hu.mono (F.le r) le_rfl).aestronglyMeasurable
        (hbu.mono fun ω h => by rwa [Real.norm_of_nonneg (hn ω)])
    have hx := (peak_pow_bound hm hK hb hs h₀.le).1
    have hy := (peak_pow_bound hm hK hb hs' h₀.le).1
    have hj := integral_mono ((hx.sub hy).const_mul (p-1)) ((hi r).const_mul p)
      (fun ω => by
        simp only [Pi.sub_apply,U,peak_insert]
        exact peak_jump hp (abs_nonneg _) (peak_nn ..))
    simp only [Pi.sub_apply] at hj
    rw [integral_const_mul,integral_const_mul,integral_sub hx hy] at hj
    have he : (∫ ω, U ω * |X T ω| ∂P) =
        (∫ ω, peak X (insert r S) ω ^ (p-1) * |X T ω| ∂P) -
        ∫ ω, peak X S ω ^ (p-1) * |X T ω| ∂P := by
      simp only [U,sub_mul]
      exact integral_sub ((peak_pow_bound hm hK hb hs h₁.le).2 T)
        ((peak_pow_bound hm hK hb hs' h₁.le).2 T)
    rw [he] at huT
    linarith only [ih hs',hj,mul_le_mul_of_nonneg_left huT h₀.le]

theorem strong_doob_grid (hp : 1 < p) (S : Finset ℝ≥0) (hs : ∀ r ∈ S, r ≤ T) :
    (∫ ω, peak X S ω ^ p ∂P) ≤ (p/(p-1)) ^ p * ∫ ω, |X T ω| ^ p ∂P := by
  let c := p/(p-1)
  have hp0 : 0 < p := by linarith
  have hp1 := sub_pos.mpr hp
  have hc : 0 < c := div_pos hp0 hp1
  have hi := (peak_pow_bound hm hK hb hs hp0.le).1
  have ht : Integrable (fun ω => |X T ω| ^ p) P := by
    refine Integrable.of_bound (((hm.stronglyMeasurable T).norm.measurable.mono (F.le T) le_rfl).pow_const p).aestronglyMeasurable
      (K^p) ?_
    filter_upwards [hb] with ω hw
    rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
    exact rpow_le_rpow (abs_nonneg _) (hw T le_rfl) hp0.le
  have hj := (peak_pow_bound hm hK hb hs hp1.le).2 T
  have hy := integral_mono (hj.const_mul (p*c)) ((ht.const_mul (c^p)).add (hi.const_mul (p-1)))
    (fun ω => by
      have h := tangent hp (mul_nonneg hc.le (abs_nonneg (X T ω))) (peak_nn X S ω)
      rw [Real.mul_rpow hc.le (abs_nonneg _)] at h
      simp only [Pi.add_apply]
      linarith only [h])
  simp only [Pi.add_apply] at hy
  rw [integral_const_mul,integral_add (ht.const_mul _) (hi.const_mul _),
    integral_const_mul,integral_const_mul] at hy
  have he := mul_le_mul_of_nonneg_left (peak_mixed hm hK hb hp S hs) hc.le
  rw [← mul_assoc,show c * (p-1) = p from div_mul_cancel₀ p hp1.ne'] at he
  change _ ≤ c^p * _
  linarith only [he,hy]

end SheTheorem.Moments
