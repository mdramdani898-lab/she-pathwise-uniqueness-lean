module
public import SheTheorem.Linear.ItoUI
public import SheTheorem.Linear.ItoPenalty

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


def grid (s t : ℝ≥0) (n i : ℕ) := s + dy (t-s) n i

theorem ascending (s t : ℝ≥0) (n) : Monotone (grid s t n) :=
  fun _ _ h => add_le_add le_rfl (dy_mono _ n h)

@[simp] theorem start (s t : ℝ≥0) (n) : grid s t n 0 = s := by simp [grid,dy_zero]
theorem finish (ht : s ≤ t) (n) : grid s t n (2^n) = t := by simp [grid,dy_end,ht]

theorem inside (ht : s ≤ t) (n) {i} (hi : i ≤ 2^n) : grid s t n i ∈ Icc s t :=
  ⟨(start s t n).symm.le.trans (ascending s t n (Nat.zero_le i)),
    (ascending s t n hi).trans_eq (finish ht n)⟩

theorem close {g : ℝ≥0 → ℝ} (ht : s ≤ t) (hc : ContinuousOn g (Icc s t)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ i < 2^n, ∀ u ∈ Icc (grid s t n i) (grid s t n (i+1)),
      |g u - g (grid s t n i)| ≤ η := by
  obtain ⟨d,hd,he⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) η hη
  have hl : Tendsto (fun n : ℕ => ((t-s : ℝ≥0):ℝ) / 2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  filter_upwards [hl.eventually (gt_mem_nhds hd)] with n hn
  intro i hi u hu
  have h₁ := inside ht n hi.le
  have h₂ := inside ht n (show i+1 ≤ 2^n from hi)
  have hs : dist u (grid s t n i) ≤ ((t-s : ℝ≥0):ℝ)/2^n := by
    rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu.1))]
    refine (sub_le_sub (NNReal.coe_le_coe.mpr hu.2) le_rfl).trans_eq ?_
    simp only [grid,dy,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_natCast,
      NNReal.coe_ofNat,Nat.cast_succ,NNReal.coe_add,NNReal.coe_one]
    ring
  rw [← Real.dist_eq]
  exact (he u ⟨h₁.1.trans hu.1,hu.2.trans h₂.2⟩ _ h₁ (hs.trans_lt hn)).le

def area (f : ℝ → ℝ) (s t : ℝ≥0) := ∫ q, f q ∂clock s t
def variation (f : ℝ → ℝ) (s t : ℝ≥0) := area (fun q => ‖f q‖) s t

def sums (s t : ℝ≥0) (E : ℝ≥0 → ℝ≥0 → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (2^n), E (grid s t n i) (grid s t n (i+1))

variable {f : ℝ → ℝ} {i j : ℝ≥0}

theorem on_sub (hf : Integrable f (clock s t)) (hi : s ≤ i) (hj : j ≤ t) :
    Integrable f (clock i j) := hf.mono_measure
  (Measure.restrict_mono (Ioc_subset_Ioc (show (s:ℝ) ≤ i from hi) (show (j:ℝ) ≤ t from hj)) le_rfl)

theorem area_diff (hf : Integrable f (clock s t)) (hi : s ≤ i) (hij : i ≤ j) (hj : j ≤ t) :
    area f s j - area f s i = area f i j := by
  have he := setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl (i:ℝ))) measurableSet_Ioc
    (show IntegrableOn f (Ioc (s:ℝ) i) volume from on_sub hf le_rfl (hij.trans hj))
    (show IntegrableOn f (Ioc (i:ℝ) j) volume from on_sub hf hi hj)
  rw [Ioc_union_Ioc_eq_Ioc (show (s:ℝ) ≤ i from hi) (show (i:ℝ) ≤ j from hij)] at he
  exact sub_eq_iff_eq_add.mpr (he.trans (add_comm _ _))

theorem sum_area (ht : s ≤ t) (hf : Integrable f (clock s t)) (n : ℕ) :
    sums s t (area f) n = area f s t := by
  have he : sums s t (area f) n = ∑ i ∈ Finset.range (2^n),
      (area f s (grid s t n (i+1)) - area f s (grid s t n i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    exact (area_diff hf (inside ht n h.le).1 (ascending s t n (Nat.le_succ i))
      (inside ht n h).2).symm
  rw [he,Finset.sum_range_sub (fun i => area f s (grid s t n i)),finish ht,start]
  simp [area,clock]

theorem sum_bound (ht : s ≤ t) (hf : Integrable f (clock s t)) (n : ℕ)
    {E : ℝ≥0 → ℝ≥0 → ℝ} (h : ∀ i < 2^n, |E (grid s t n i) (grid s t n (i+1))| ≤
      K * variation f (grid s t n i) (grid s t n (i+1))) :
    |sums s t E n| ≤ K * variation f s t := by
  unfold variation
  rw [← sum_area ht hf.norm n,sums,sums,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi))

theorem integral_bound (f : ℝ → ℝ) (i j) : |area f i j| ≤ variation f i j :=
  norm_integral_le_integral_norm (μ := clock i j) f

theorem sum_limit (ht : s ≤ t) (hf : Integrable f (clock s t))
    {g : ℝ≥0 → ℝ} (hc : ContinuousOn g (Icc s t))
    {E : ℝ≥0 → ℝ≥0 → ℝ}
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ i < 2^n,
      let u := grid s t n i
      let v := grid s t n (i+1)
      |E u v - g u * area f u v| ≤ η * variation f u v) :
    Tendsto (sums s t E) atTop (𝓝 (area (fun q => g q.toNNReal * f q) s t)) := by
  let b (q : ℝ) := g q.toNNReal * f q
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hb : Integrable b (clock s t) := by
    have hg : ContinuousOn (fun q : ℝ => g q.toNNReal) (Ioc (s:ℝ) t) :=
      hc.comp continuous_real_toNNReal.continuousOn (fun _ hu => Ioc_subset_Icc_self (clock_mem hu))
    apply (hf.norm.const_mul M).mono'
      ((hg.aestronglyMeasurable measurableSet_Ioc).mul hf.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right (hM _ (Ioc_subset_Icc_self (clock_mem hq))) (norm_nonneg _)
  have hv : 0 ≤ variation f s t := integral_nonneg fun _ => norm_nonneg _
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let η := ε / (2 * variation f s t + 1)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [h η hη,close ht hc hη] with n hn ho
  rw [Real.dist_eq]
  change |sums s t E n - area b s t| < _
  rw [← sum_area ht hb n,sums,sums,← Finset.sum_sub_distrib]
  have hs : 2 * η * variation f s t < ε := by
    have ha : η * (2 * variation f s t + 1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  refine lt_of_le_of_lt (sum_bound ht hf n (E := fun i j => E i j - area b i j) ?_) hs
  intro i hi
  let u := grid s t n i
  let v := grid s t n (i+1)
  have hi' := on_sub hf (inside ht n hi.le).1 (inside ht n hi).2
  have hb' := on_sub hb (inside ht n hi.le).1 (inside ht n hi).2
  have hd : |g u * area f u v - area b u v| ≤ η * variation f u v := by
    rw [area,area,← integral_const_mul,← integral_sub (hi'.const_mul _) hb',variation,area,
      ← integral_const_mul,← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hi'.norm.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    simp only [b,← sub_mul,norm_mul,Real.norm_eq_abs,abs_sub_comm (g u)]
    exact mul_le_mul_of_nonneg_right (ho i hi _ (Ioc_subset_Icc_self (clock_mem hq))) (abs_nonneg _)
  exact (abs_sub_le _ (g u * area f u v) _).trans
    ((add_le_add (hn i hi) hd).trans_eq (by ring))

end SheTheorem.Linear.Ito
