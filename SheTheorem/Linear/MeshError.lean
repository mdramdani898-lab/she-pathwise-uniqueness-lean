module
public import SheTheorem.Linear.BlockError
public import SheTheorem.TestMesh


@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear
open WeightedConvolution


namespace Mesh
open TestMesh

variable {T t : ℝ≥0} {a γ M : ℝ}

def width (ht : 0 < t) (n : ℕ) : PositiveExponent :=
  ⟨(t:ℝ) / ((n:ℝ)+1),by positivity⟩

theorem shrink (ht : 0 < t) : Tendsto (fun n => (width ht n).val) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ =>
    le_add_of_nonneg_right (a := (n:ℝ)) zero_le_one) tendsto_natCast_atTop_atTop)

theorem sum_blocks {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc 0 (t:ℝ))) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), ∫ q in Ioc (node t n j) (node t n (j+1)), f q)
      = ∫ q in Ioc 0 (t:ℝ), f q := by
  have adj := intervalIntegral.sum_integral_adjacent_intervals (a := node t n)
    (f := f) (μ := volume) (n := n+1) (fun j hj =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (mono t n (Nat.le_succ j))).mpr
        (hf.mono_set (Ioc_subset_Ioc (nonneg _ _ _) (le_end _ _ hj))))
  rw [node_zero,node_end,intervalIntegral.integral_of_le (show (0:ℝ) ≤ t from t.property)] at adj
  refine Eq.trans ?_ adj
  exact Finset.sum_congr rfl fun j _ => (intervalIntegral.integral_of_le
    (mono t n (Nat.le_succ j))).symm

theorem fourth (e : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, e j)^4 ≤ (N:ℝ)^3 * ∑ j ∈ Finset.range N, (e j)^4 := by
  have hs (f : ℕ → ℝ) :
      (∑ j ∈ Finset.range N, f j)^2 ≤ (N:ℝ) * ∑ j ∈ Finset.range N, (f j)^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun _ => (1:ℝ)) f
  have h := pow_le_pow_left₀ (sq_nonneg _) (hs e) 2
  rw [mul_pow,← pow_mul] at h
  have h' := hs fun j => (e j)^2
  simp only [← pow_mul] at h'
  refine h.trans ((mul_le_mul_of_nonneg_left h' (sq_nonneg _)).trans_eq ?_)
  rw [← mul_assoc,← pow_succ]

/-- Exactly the fourth power of the small parameter in (23). -/
theorem power (ht : 0 < t) (n : ℕ) (γ : ℝ) :
    ((n:ℝ)+1)^3 * (Residual.scale γ (width ht n))^2 =
      (t:ℝ)^3 * ((width ht n).val^(γ-3/4))^4 := by
  let h := width ht n
  have ht' : (t:ℝ) = ((n:ℝ)+1) * h.val := by
    unfold h width; dsimp; field_simp
  conv => rhs; lhs; rw [ht',mul_pow]
  rw [mul_assoc]
  congr 1
  unfold Residual.scale
  rw [← Real.rpow_mul_natCast h.property.le,← Real.rpow_mul_natCast h.property.le,
    ← Real.rpow_natCast h.val 3,← Real.rpow_add h.property]
  congr 1
  push_cast
  ring

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {R : PositiveExponent → SolutionField Ω}

theorem normalized_bound (ht : 0 < t) (htT : t ≤ T)
    (hp : ∀ h, PredictableField F (R h)) (hb : Residual.Bounds P a γ T R M)
    (n : ℕ) (e : ℕ → ℝ) (he : ∀ j < n+1, 0 ≤ e j ∧
      e j ≤ 2 * √((spatialMeasure a).real univ) *
        (M * Residual.scale γ (width ht n) *
          ∫ q in Ioc (node t n j) (node t n (j+1)),
            Residual.energy P a (R (width ht n)) q)^(1/4:ℝ)) :
    ((∑ j ∈ Finset.range (n+1), e j) / (width ht n).val^(γ-3/4))^4 ≤
      (t:ℝ)^3 * (2 * √((spatialMeasure a).real univ))^4 * M *
        ((∫ q in Ioc (0:ℝ) T, Residual.energy P a (R (width ht n)) q) /
          Residual.scale γ (width ht n)) := by
  let h := width ht n
  let f := Residual.energy P a (R h)
  let B := 2 * √((spatialMeasure a).real univ)
  have hn : ∀ q, 0 ≤ f q := Residual.energy_nn _ _ _
  have hm := hb.nn
  have hs := Residual.scale_pos γ h
  have hi : IntegrableOn f (Ioc (0:ℝ) T) := by
    refine Integrable.mono' (integrable_const (M * Residual.scale γ h))
      (Residual.energy_meas P a (hp h)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    rw [Real.norm_of_nonneg (hn _)]
    exact hb.bound h q (Real.toNNReal_le_iff_le_coe.mpr hq.2)
  have sub : Ioc 0 (t:ℝ) ⊆ Ioc 0 (T:ℝ) := Ioc_subset_Ioc_right htT
  have hj : (∑ j ∈ Finset.range (n+1), (e j)^4) ≤
      B^4 * (M * Residual.scale γ h) * ∫ q in Ioc (0:ℝ) T, f q := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hi (ae_of_all _ hn) (ae_of_all _ fun _ => @sub _)) (by positivity))
    rw [← sum_blocks (hi.mono_set sub) n, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hJ
    obtain ⟨h₁,h₂⟩ := he j (Finset.mem_range.mp hJ)
    refine (pow_le_pow_left₀ h₁ h₂ 4).trans_eq ?_
    rw [mul_pow,← Real.rpow_mul_natCast (mul_nonneg (mul_nonneg hm hs.le) (integral_nonneg hn)),
      show (1/4:ℝ) * ↑(4:ℕ) = 1 by norm_num,Real.rpow_one,← mul_assoc]
  have hd := Real.rpow_pos_of_pos h.property (γ-3/4)
  rw [div_pow,div_le_iff₀ (pow_pos hd 4)]
  refine (fourth e (n+1)).trans ((mul_le_mul_of_nonneg_left hj (by positivity)).trans_eq ?_)
  push_cast
  change _ = (t:ℝ)^3 * B^4 * M * ((∫ q in Ioc (0:ℝ) T, f q) /
    Residual.scale γ h) * (h.val^(γ-3/4))^4
  have hx := power ht n γ
  change _ = (t:ℝ)^3 * (h.val^(γ-3/4))^4 at hx
  rw [← mul_div_assoc,div_mul_eq_mul_div,eq_div_iff hs.ne']
  linear_combination B^4 * M * (∫ q in Ioc (0:ℝ) T, f q) * hx

/-- A normalized little-o estimate, and its endpoint consequence. -/
theorem vanish (ht : 0 < t) (htT : t ≤ T) (hg : 3/4 ≤ γ)
    (hp : ∀ h, PredictableField F (R h)) (hb : Residual.Bounds P a γ T R M)
    (e : ℕ → ℕ → ℝ) (he : ∀ᶠ n in atTop, ∀ j < n+1, 0 ≤ e n j ∧
      e n j ≤ 2 * √((spatialMeasure a).real univ) *
        (M * Residual.scale γ (width ht n) *
          ∫ q in Ioc (node t n j) (node t n (j+1)),
            Residual.energy P a (R (width ht n)) q)^(1/4:ℝ)) :
    Tendsto (fun n => (∑ j ∈ Finset.range (n+1), e n j) /
      (width ht n).val^(γ-3/4)) atTop (𝓝 0) ∧
    Tendsto (fun n => ∑ j ∈ Finset.range (n+1), e n j) atTop (𝓝 0) := by
  have lim := ((hb.limit (h := width ht) (shrink ht)).const_mul
    ((t:ℝ)^3 * (2 * √((spatialMeasure a).real univ))^4 * M)).sqrt.sqrt
  simp only [mul_zero,sqrt_zero] at lim
  have hn : ∀ᶠ n in atTop, 0 ≤ ∑ j ∈ Finset.range (n+1), e n j := by
    filter_upwards [he] with n h
    exact Finset.sum_nonneg fun j hj => (h j (Finset.mem_range.mp hj)).1
  have hl : Tendsto (fun n => (∑ j ∈ Finset.range (n+1), e n j) /
      (width ht n).val^(γ-3/4)) atTop (𝓝 0) := by
    refine squeeze_zero' (hn.mono fun n h => div_nonneg h
      (Real.rpow_pos_of_pos (width ht n).property _).le) ?_ lim
    filter_upwards [he] with n h
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact normalized_bound ht htT hp hb n _ h
  refine ⟨hl,squeeze_zero' hn ?_ hl⟩
  filter_upwards [hn,(shrink ht).eventually (gt_mem_nhds zero_lt_one)] with n h hlt
  exact le_div_self h (Real.rpow_pos_of_pos (width ht n).property _)
    (Real.rpow_le_one (width ht n).property.le (le_of_lt hlt) (sub_nonneg.mpr hg))

end Mesh
end SheTheorem.Linear
