module
public import SheTheorem.DyadicNoise
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem

/-- Hat of height one at the midpoint of the j-th dyadic cell in normalized time. -/
def dyadicHat (n j : ℕ) (x : unitInterval) : ℝ :=
  max 0 (1 - |2 * ((2:ℝ)^n * x.val - j) - 1|)

private theorem hat_unique {n i j : ℕ} {x : unitInterval}
    (hi : dyadicHat n i x ≠ 0) (hj : dyadicHat n j x ≠ 0) : i = j := by
  have bounds (k : ℕ) (hk : dyadicHat n k x ≠ 0) :
      (k:ℝ) < 2^n * x.val ∧ 2^n * x.val < k+1 := by
    have h : 0 < 1 - |2 * ((2:ℝ)^n * x.val - k) - 1| := by
      by_contra! h
      exact hk (max_eq_left h)
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (show |2 * ((2:ℝ)^n * x.val - k) - 1| < 1 by linarith)
    constructor <;> linarith
  have hi' := bounds i hi
  have hj' := bounds j hj
  rcases lt_trichotomy i j with h | h | h
  · have : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    linarith
  · exact h
  · have : (j:ℝ)+1 ≤ i := by exact_mod_cast h
    linarith

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ≥0 m} (W : WhiteNoise P F) (D : SpatialCell) (T : ℝ≥0)

def dyadicNoiseSample (ω : Ω) (n j : ℕ) := W.cumulative D (dyadicTime T n j) ω

/-- New midpoint value minus the parent segment's value there. -/
def midpointCorrection (ω : Ω) (n j : ℕ) : ℝ :=
  dyadicNoiseSample W D T ω (n+1) (2*j+1) -
    (dyadicNoiseSample W D T ω n j + dyadicNoiseSample W D T ω n (j+1))/2

def interpolationStep (ω : Ω) (n : ℕ) : C(unitInterval, ℝ) where
  toFun x := ∑ j : Fin (2^n), dyadicHat n j x * midpointCorrection W D T ω n j
  continuous_toFun := by unfold dyadicHat; fun_prop

def noiseInterpolant (ω : Ω) (n : ℕ) : C(unitInterval, ℝ) :=
  ⟨fun x => (1-x.val) * dyadicNoiseSample W D T ω 0 0 + x.val * dyadicNoiseSample W D T ω 0 1, by fun_prop⟩ +
    ∑ k ∈ Finset.range n, interpolationStep W D T ω k

theorem interpolationStep_bound (ω : Ω) (n : ℕ)
    (good : ∀ j : Fin (2^(n+1)), dyadicEdge W D T (n+1) j ω < ↑((9/10 : ℝ≥0)^(n+1))) :
    ∀ x, |interpolationStep W D T ω n x| ≤ (9/10 : ℝ)^(n+1) := by
  intro x
  classical
  change |∑ j : Fin (2^n), _| ≤ _
  by_cases hex : ∃ j : Fin (2^n), dyadicHat n j x ≠ 0
  · obtain ⟨j,hj⟩ := hex
    rw [Finset.sum_eq_single j]
    · rw [abs_mul]
      have hhat : |dyadicHat n j x| ≤ 1 := by
        rw [abs_of_nonneg (show 0 ≤ dyadicHat n j x from le_max_left ..)]
        apply max_le
        all_goals linarith [abs_nonneg (2 * ((2:ℝ)^n*x.val-j)-1)]
      have hstep (i : ℕ) (hi : i < 2^(n+1)) :
          |dyadicNoiseSample W D T ω (n+1) (i+1) - dyadicNoiseSample W D T ω (n+1) i| ≤ (9/10:ℝ)^(n+1) := by
        have hh := (good ⟨i,hi⟩).le
        change edist _ _ ≤ _ at hh
        rw [edist_dist] at hh
        rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hh
        simpa [Real.dist_eq, dyadicNoiseSample] using hh
      have hjb := j.isLt
      have h₁ := hstep (2*j) (by rw [pow_succ]; omega)
      have h₂ := hstep (2*j+1) (by rw [pow_succ]; omega)
      have hd (k : ℕ) : dyadicNoiseSample W D T ω (n+1) (2*k) = dyadicNoiseSample W D T ω n k := by
        simp [dyadicNoiseSample, dyadicTime_double]
      rw [hd] at h₁
      rw [show 2*(j:ℕ)+1+1 = 2*(j+1) by omega, hd] at h₂
      apply mul_le_of_le_one_left (abs_nonneg _) hhat |>.trans
      unfold midpointCorrection
      rw [abs_le] at *
      grind
    · intro k _ hk
      have : dyadicHat n k x = 0 := by
        by_contra hh
        exact hk (Fin.ext (hat_unique hh hj))
      simp [this]
    · simp
  · simp only [not_exists, not_not] at hex
    simp [hex]; positivity

theorem noiseInterpolant_dist_succ (ω : Ω) (n : ℕ)
    (good : ∀ j : Fin (2^(n+1)), dyadicEdge W D T (n+1) j ω < ↑((9/10 : ℝ≥0)^(n+1))) :
    dist (noiseInterpolant W D T ω n) (noiseInterpolant W D T ω (n+1)) ≤ (9/10 : ℝ)^(n+1) := by
  apply ContinuousMap.dist_le_iff_of_nonempty.mpr
  intro x
  simpa [noiseInterpolant, Finset.sum_range_succ, ← add_assoc, Real.dist_eq]
    using interpolationStep_bound W D T ω n good x

theorem ae_noiseInterpolant_limit :
    ∀ᵐ ω ∂P, ∃ f : C(unitInterval, ℝ), Tendsto (noiseInterpolant W D T ω) atTop (𝓝 f) := by
  filter_upwards [ae_eventually_dyadicEdges W D T] with ω hω
  obtain ⟨N,hN⟩ := eventually_atTop.mp hω
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_summable_dist
  apply (summable_nat_add_iff N).mp
  apply Summable.of_nonneg_of_le (fun _ => dist_nonneg) _ (summable_geometric_of_lt_one
    (by norm_num : 0 ≤ (9/10 : ℝ)) (by norm_num))
  intro k
  exact (noiseInterpolant_dist_succ W D T ω _ (hN _ (by omega))).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))

/-- The finite sum of hats interpolates the two actual observations bracketing x. -/
theorem noiseInterpolant_on_cell (ω : Ω) (n : ℕ) (j : Fin (2^n)) (x : unitInterval)
    (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (hx : (2:ℝ)^n*x.val = j.val + u) :
    noiseInterpolant W D T ω n x =
      (1-u)*dyadicNoiseSample W D T ω n j + u*dyadicNoiseSample W D T ω n (j.val+1) := by
  induction n generalizing u with
  | zero =>
    have hj : j.val = 0 := by have := j.isLt; simp_all
    simp [noiseInterpolant] at hx ⊢
    rw [hx]
  | succ n ih =>
    let k : Fin (2^n) := ⟨j.val/2, by have h := j.isLt; have he : 2^(n+1) = 2^n*2 := pow_succ _ _; omega⟩
    let v : ℝ := ((j.val % 2 : ℕ) + u)/2
    have hpar : j.val = 2*k.val + j.val%2 := by dsimp [k]; omega
    have hc : (j.val:ℝ) = 2*(k.val:ℝ)+(j.val%2:ℕ) := by exact_mod_cast hpar
    have hmod : j.val%2 = 0 ∨ j.val%2 = 1 := by omega
    have hv : v ∈ Icc (0:ℝ) 1 := by
      obtain ⟨h0,h1⟩ := hu
      rcases hmod with h | h <;> simp [v,h] <;> constructor <;> linarith
    have hx' : (2:ℝ)^n*x.val = k.val+v := by
      rw [pow_succ] at hx
      dsimp [v]
      linarith
    have hs : interpolationStep W D T ω n x = dyadicHat n k x * midpointCorrection W D T ω n k := by
      change (∑ l : Fin (2^n), dyadicHat n l x * midpointCorrection W D T ω n l) = _
      apply Finset.sum_eq_single k
      · intro l _ hl
        have hd : (l.val:ℝ)+1 ≤ k.val ∨ (k.val:ℝ)+1 ≤ l.val := by
          rcases lt_or_gt_of_ne (show l.val ≠ k.val from fun he => hl (Fin.ext he)) with h | h
          · left; exact_mod_cast h
          · right; exact_mod_cast h
        have hz : dyadicHat n l x = 0 := by
          apply max_eq_left
          obtain ⟨h0,h1⟩ := hv
          rw [hx']
          rcases hd with h | h
          · rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos (by linarith)]; linarith
        rw [hz,zero_mul]
      · simp
    have step : noiseInterpolant W D T ω (n+1) x =
        noiseInterpolant W D T ω n x + interpolationStep W D T ω n x := by
      simp [noiseInterpolant, Finset.sum_range_succ, ← add_assoc]
    rw [step, ih k v hv hx', hs]
    have he (l : ℕ) : dyadicNoiseSample W D T ω (n+1) (2*l) = dyadicNoiseSample W D T ω n l := by
      simp [dyadicNoiseSample, dyadicTime_double]
    unfold dyadicHat midpointCorrection
    rw [hx']
    obtain ⟨h0,h1⟩ := hu
    rcases hmod with hm | hm
    · have hj : j.val = 2*k.val := by omega
      rw [hj, he]
      simp only [v, hm, Nat.cast_zero, zero_add]
      rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      ring
    · have hj : j.val = 2*k.val+1 := by omega
      rw [hj, show 2*k.val+1+1 = 2*(k.val+1) by omega, he]
      simp only [v, hm, Nat.cast_one]
      rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
      ring

theorem cumulative_tendstoInMeasure {u : ℕ → ℝ≥0} {t : ℝ≥0} (hu : Tendsto u atTop (𝓝 t)) :
    TendstoInMeasure P (fun n => W.cumulative D (u n)) atTop (W.cumulative D t) := by
  apply tendstoInMeasure_of_ne_top
  intro ε hε hfin
  let C : ℝ≥0∞ := ↑(gaussianFourthConstant * (volume D.carrier).toNNReal^2)
  have hc : C ≠ ∞ := ENNReal.coe_ne_top
  have he := tendsto_iff_edist_tendsto_0.mp hu
  have hbound : Tendsto (fun n => (C * edist (u n) t ^ (2 : ℕ)) / ε^4) atTop (𝓝 0) := by
    simp only [div_eq_mul_inv]
    have hlim := ENNReal.Tendsto.const_mul (a := C) (ENNReal.Tendsto.pow (n := 2) he) (Or.inr hc)
    simpa [hε.ne'] using ENNReal.Tendsto.mul_const (b := (ε^4)⁻¹) hlim (Or.inr (by simp [hε.ne']))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound (fun _ => bot_le)
  intro n
  let d := fun ω => edist (W.cumulative D (u n) ω) (W.cumulative D t ω)
  have hm : Measurable d := (W.measurable _).edist (W.measurable _)
  calc
    _ ≤ P {ω | ε^4 ≤ (d ω)^4} := measure_mono fun _ hh => pow_le_pow_left' hh 4
    _ ≤ _ := meas_ge_le_lintegral_div (hm.pow_const 4).aemeasurable (by simp [hε.ne']) (by simp [hfin])
    _ ≤ _ := by
      simp only [div_eq_mul_inv]; apply mul_le_mul_left
      simpa only [ENNReal.rpow_ofNat] using (W.cumulative_kolmogorov D).kolmogorovCondition (u n) t

/-- A continuous path indexed by the fraction of the given horizon. -/
def cumulativeContinuousPath (ω : Ω) : C(unitInterval, ℝ) :=
  limUnder atTop (noiseInterpolant W D T ω)

theorem cumulativeContinuousPath_ae (x : unitInterval) :
    (fun ω => cumulativeContinuousPath W D T ω x) =ᵐ[P]
      W.cumulative D (T * x.val.toNNReal) := by
  let j (n : ℕ) : Fin (2^n) :=
    ⟨min ⌊(2:ℝ)^n*x.val⌋₊ (2^n-1), by
      have hp : 0 < (2:ℕ)^n := by positivity
      omega⟩
  let u (n : ℕ) := (2:ℝ)^n*x.val - (j n).val
  have hu (n) : u n ∈ Icc (0:ℝ) 1 := by
    have hx0 : 0 ≤ (2:ℝ)^n * x.val := mul_nonneg (by positivity) x.property.1
    have hx1 : (2:ℝ)^n*x.val ≤ 2^n := by simpa using mul_le_mul_of_nonneg_left x.property.2 (by positivity : 0 ≤ (2:ℝ)^n)
    have hj := Nat.floor_le hx0
    have hn : 1 ≤ (2:ℕ)^n := Nat.one_le_two_pow
    dsimp [u,j]
    rw [Nat.cast_min, Nat.cast_sub hn]
    push_cast
    have hh := Nat.lt_floor_add_one ((2:ℝ)^n*x.val)
    constructor <;> grind
  let z : ℝ≥0 := T * x.val.toNNReal
  have ht : Tendsto (fun n => dyadicTime T n (j n)) atTop (𝓝 z) := by
    apply NNReal.tendsto_coe.mp
    rw [tendsto_iff_dist_tendsto_zero]
    have hgeom := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n : ℕ => (T:ℝ)*(1/2:ℝ)^n) atTop (𝓝 0) by
        simpa using (tendsto_const_nhds (x := (T:ℝ))).mul hgeom)
      (fun _ => dist_nonneg) _
    intro n
    have he : ((j n).val:ℝ) = 2^n*x.val - u n := by simp [u]
    have hinv : (2:ℝ)^n*(1/2:ℝ)^n = 1 := by rw [← mul_pow]; norm_num
    have err : ((dyadicTime T n (j n):ℝ≥0):ℝ) - z = -(u n * ((T:ℝ)*(1/2:ℝ)^n)) := by
      simp only [z, dyadicTime, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div,
        NNReal.coe_natCast, NNReal.coe_one, NNReal.coe_ofNat, Real.coe_toNNReal _ x.property.1]
      rw [he]
      linear_combination (T:ℝ)*x.val*hinv
    simp only [Real.dist_eq, err, abs_neg, abs_mul, abs_of_nonneg (hu n).1,
      abs_of_nonneg (by positivity : 0 ≤ (T:ℝ)*(1/2:ℝ)^n)]
    exact mul_le_of_le_one_left (by positivity) (hu n).2
  obtain ⟨k,hk,ha⟩ := (cumulative_tendstoInMeasure W D ht).exists_seq_tendsto_ae
  filter_upwards [ha, ae_noiseInterpolant_limit W D T, ae_eventually_dyadicEdges W D T] with ω hω hl hg
  obtain ⟨f,hf⟩ := hl
  have hlim : Tendsto (fun i => noiseInterpolant W D T ω (k i) x) atTop (𝓝 (f x)) :=
    ((continuous_eval_const x).continuousAt.tendsto.comp hf).comp hk.tendsto_atTop
  have herror : Tendsto (fun n => noiseInterpolant W D T ω n x - dyadicNoiseSample W D T ω n (j n))
      atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero' (.of_forall fun _ => dist_nonneg)
      _ (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (9/10:ℝ)) (by norm_num))
    filter_upwards [hg] with n hn
    rw [noiseInterpolant_on_cell W D T ω n (j n) x (u n) (hu n) (by simp [u])]
    have he := (hn (j n)).le
    change edist _ _ ≤ _ at he
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (by positivity)] at he
    simp only [Real.dist_eq,sub_zero]
    rw [show (1-u n)*_ + u n*_ - _ = u n * (dyadicNoiseSample W D T ω n ((j n).val+1) -
      dyadicNoiseSample W D T ω n (j n)) by ring, abs_mul, abs_of_nonneg (hu n).1]
    apply (mul_le_of_le_one_left (abs_nonneg _) (hu n).2).trans
    simpa [Real.dist_eq,dyadicNoiseSample] using he
  have hsum := (herror.comp hk.tendsto_atTop).add hω
  have heq : f x = W.cumulative D z ω := tendsto_nhds_unique hlim (by
    simpa [Function.comp_def,dyadicNoiseSample] using hsum)
  simpa [cumulativeContinuousPath,hf.limUnder_eq] using heq

theorem cumulativeContinuousPath_measurable [F.IsComplete P] (x : unitInterval) :
    Measurable[F (T * x.val.toNNReal)] (fun ω => cumulativeContinuousPath W D T ω x) := by
  intro S hS
  have hm := W.past (T * x.val.toNNReal) (D.rectangle 0 (T * x.val.toNNReal))
    (fun p hp => hp.1.2)
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hm hS)
  filter_upwards [cumulativeContinuousPath_ae W D T x] with ω hω
  change (cumulativeContinuousPath W D T ω x ∈ S) ↔ (W.cumulative D (T * x.val.toNNReal) ω ∈ S)
  rw [hω]

end SheTheorem
