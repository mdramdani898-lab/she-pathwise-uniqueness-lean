module
public import SheTheorem.WeakExistence.TemperedCriterion

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Strip
open Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {f : CTem}
    {V : ℕ → SolutionField Ω} {b σ : Coefficient} {φ : StateMollifier}

def liftPlane (T : ℝ≥0) (f : CTem) (H : SolutionField Ω) (z : Plane) :=
  centered f H (clamp T z)

omit m in
theorem continuous_liftPlane (T : ℝ≥0) (f : CTem) {H : SolutionField Ω}
    (hc : ∀ ω, Continuous (fun p : ℝ≥0 × ℝ => H p.1 ω p.2)) (ω : Ω) :
    Continuous (fun z => liftPlane T f H z ω) :=
  ((hc ω).sub (continuous_initial f)).comp
    (((continuous_real_toNNReal.comp continuous_fst).min continuous_const).prodMk continuous_snd)

theorem family_tail {T : ℝ≥0} (hv : FamilyAt b σ φ W f T V) (a : PositiveExponent) :
    ∃ A : ℝ, ∀ i, 0 < i → ∀ k : ℤ, ∀ L : ℝ, 0 < L →
      P {ω | ¬ Control (fun z => liftPlane T f (V i) z ω) k a.val L} ≤ tileTail A (a.val/2) L := by
  let β : PositiveExponent := ⟨a.val/2,half_pos a.property⟩
  obtain ⟨M,A,ha⟩ := hv.bounds β
  refine ⟨A,fun i hi k L hl => ?_⟩
  have hh := weighted_tail ((ha i hi).2.estimate β.property.le) β.property
    (continuous_liftPlane T f (hv.continuous i hi)) k hl
  rwa [show 2*β.val = a.val by dsimp [β]; ring] at hh

theorem temporal_bound {a : PositiveExponent} {L : ℝ} {k : ℤ} {X : Plane → ℝ}
    {β s t : ℝ} {n : ℕ} (hb : 0 ≤ β) (he : β ≤ a.val) (hl : 0 < L)
    (hs : s ∈ Ioo ((k:ℝ)-1) (k+1)) (ht : t ∈ Ioo ((k:ℝ)-1) (k+1))
    (hd : dist s t ≤ mesh n) (h : Control X k β L) (x : ℝ) :
    temWeight a x * |X (s,x) - X (t,x)| ≤ 199 * L * exp β * rate^n := by
  have hx : x ∈ Ioo ((⌊x⌋:ℝ)-1) (⌊x⌋+1) :=
    ⟨by linarith [Int.floor_le x],Int.lt_floor_add_one _⟩
  have hu := h ⌊x⌋ n (s,x) (t,x) ⟨hs,hx⟩ ⟨ht,hx⟩
    (by simpa [Prod.dist_eq] using hd)
  rw [Real.dist_eq] at hu
  have hj : |(⌊x⌋:ℝ)| ≤ |x|+1 := by
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,le_abs_self x,neg_le_abs x]
  have hw : temWeight a x * exp (β * |(⌊x⌋:ℝ)|) ≤ exp β := by
    rw [temWeight,← exp_add]
    apply exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hj hb,mul_le_mul_of_nonneg_right he (abs_nonneg x)]
  refine (mul_le_mul_of_nonneg_left hu (show 0 ≤ temWeight a x from (exp_pos _).le)).trans ?_
  have hr := rate_pos
  convert mul_le_mul_of_nonneg_left hw (show 0 ≤ 199*L*rate^n by positivity) using 1 <;> ring

theorem ae_regular (hv : ∀ T, FamilyAt b σ φ W f T V) {i : ℕ} (hi : 0 < i) :
    ∀ᵐ ω ∂P, Regular (fun t x => V i t ω x) := by
  let Y (N : ℕ) := liftPlane N f (V i)
  have hgood (N m : ℕ) (k : ℤ) : ∀ᵐ ω ∂P, ∃ L : ℝ, 0 < L ∧
      Control (fun z => Y N z ω) k (CTem.seqExponent m).val L := by
    let β : PositiveExponent := ⟨(CTem.seqExponent m).val/2,half_pos (CTem.seqExponent m).property⟩
    obtain ⟨M,A,ha⟩ := (hv N).bounds β
    have hh := ae_control ((ha i hi).2.estimate β.property.le) β.property
      (continuous_liftPlane N f ((hv N).continuous i hi)) k
    rwa [show 2*β.val = (CTem.seqExponent m).val by dsimp [β]; ring] at hh
  filter_upwards [ae_all_iff.mpr fun N => ae_all_iff.mpr fun m =>
    ae_all_iff.mpr (hgood N m)] with ω hw
  let u (t : ℝ≥0) (x : ℝ) := V i t ω x - initial f t x
  suffices hu : Regular u by
    simpa only [u,sub_add_cancel] using hu.add (regular_heat f)
  intro a t ε he
  obtain ⟨m,hm⟩ := CTem.exists_seqExponent_le a
  obtain ⟨N,hN⟩ := exists_nat_gt t
  let k := ⌊(t:ℝ)⌋
  obtain ⟨L,hl,h⟩ := hw N m k
  have hr : Tendsto (fun n : ℕ => 199 * L * exp (CTem.seqExponent m).val * rate^n)
      atTop (𝓝 0) := by simpa using rate_zero.const_mul (199 * L * exp (CTem.seqExponent m).val)
  obtain ⟨n,hn⟩ := (hr.eventually (gt_mem_nhds he)).exists
  have ht : (t:ℝ) ∈ Ioo ((k:ℝ)-1) (k+1) :=
    ⟨by dsimp [k]; linarith [Int.floor_le (t:ℝ)], Int.lt_floor_add_one _⟩
  filter_upwards [gt_mem_nhds hN, (NNReal.continuous_coe.tendsto t).eventually
    (isOpen_Ioo.mem_nhds ht), Metric.ball_mem_nhds t (show 0 < mesh n by unfold mesh; positivity)]
    with s hs hs' hd x
  have hh := (temporal_bound (CTem.seqExponent m).property.le hm hl hs' ht
    (show dist (s:ℝ) t ≤ mesh n from (Metric.mem_ball.mp hd).le) h x).trans hn.le
  have eq (r : ℝ≥0) (hr : r ≤ ↑N) : Y N (r,x) ω = u r x := by
    simp only [Y,liftPlane,centered,clamp,Real.toNNReal_coe,min_eq_left hr,u]
  rwa [eq s hs.le,eq t hN.le] at hh

theorem ae_tempered (hv : ∀ T, FamilyAt b σ φ W f T V) {i : ℕ} (hi : 0 < i) :
    ∀ᵐ ω ∂P, ∃ v : C(ℝ≥0, CTem), ∀ t x, v t x = V i t ω x := by
  filter_upwards [ae_regular hv hi] with ω hw
  exact hw.path f ((hv 0).start i hi ω) fun t =>
    ((hv 0).continuous i hi ω).comp (continuous_const.prodMk continuous_id')

end SheTheorem.Strip
