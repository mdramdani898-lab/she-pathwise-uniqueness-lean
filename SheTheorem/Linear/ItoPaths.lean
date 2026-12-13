module
public import SheTheorem.Linear.ItoPartition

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

theorem cont₀ : Continuous ψ := continuous_iff_continuousAt.mpr fun z => (dψ z).continuousAt
theorem cont₁ : Continuous ψ₁ := continuous_iff_continuousAt.mpr fun z => (dψ₁ z).continuousAt
theorem cont₂ : Continuous ψ₂ := by
  unfold ψ₂
  have hc : Continuous neg := continuous_id'.neg.max continuous_const
  exact (continuous_const.mul hc).div ((continuous_const.add hc).pow _)
    (fun z => (pow_pos (pos z) _).ne')

theorem lip (x y : ℝ) : |ψ x - ψ y| ≤ |x-y| := by
  simpa only [one_mul] using mvt dψ y x (fun z _ => abs₁ z)

def move (V N : ℝ≥0 → Ω → ℝ) (ω : Ω) (i j : ℝ≥0) :=
  ψ (V j ω) - ψ (V i ω + (N j ω - N i ω))

def charge (V C : ℝ≥0 → Ω → ℝ) (ω : Ω) (i j : ℝ≥0) :=
  ψ₂ (V i ω) * (C j ω - C i ω)

variable {f : ℝ → ℝ} {ω : Ω}

theorem move_sums (ht : s ≤ t) (hf : Integrable f (clock s t))
    (hc : ContinuousOn (fun u => V u ω) (Icc s t)) (hn : Continuous (fun u => N u ω))
    (he : ∀ u ∈ Icc s t, V u ω = K + area f s u + N u ω) :
    (∀ n, |sums s t (move V N ω) n| ≤ 1 * variation f s t) ∧
    Tendsto (sums s t (move V N ω)) atTop
      (𝓝 (area (fun q => ψ₁ (V q.toNNReal ω) * f q) s t)) := by
  have eq (n i : ℕ) (hi : i < 2^n) :
      V (grid s t n (i+1)) ω - (V (grid s t n i) ω +
        (N (grid s t n (i+1)) ω - N (grid s t n i) ω)) =
      area f (grid s t n i) (grid s t n (i+1)) := by
    rw [he _ (inside ht n hi),he _ (inside ht n hi.le),← area_diff hf (inside ht n hi.le).1
      (ascending s t n (Nat.le_succ i)) (inside ht n hi).2]
    ring
  constructor
  · intro n
    apply sum_bound ht hf n
    intro i hi
    rw [one_mul]
    exact (lip _ _).trans ((congrArg abs (eq n i hi)).le.trans (integral_bound f _ _))
  apply sum_limit ht hf (g := fun u => ψ₁ (V u ω)) (cont₁.comp_continuousOn hc)
  intro η hη
  have hp : 0 < η / 18 := by positivity
  filter_upwards [close ht hc hp,close ht hn.continuousOn hp] with n hv hw
  intro i hi
  let u := grid s t n i
  let v := grid s t n (i+1)
  have he' : V v ω - (V u ω + (N v ω - N u ω)) = area f u v := eq n i hi
  have hb := shift (V u ω) (V v ω) (V u ω + (N v ω - N u ω))
  rw [he',add_sub_cancel_left] at hb
  have hg : v ∈ Icc u v := ⟨ascending s t n (Nat.le_succ i),le_rfl⟩
  apply hb.trans
  apply mul_le_mul _ (integral_bound f u v) (abs_nonneg _) hη.le
  refine (min_le_right ..).trans ?_
  have ha : |area f u v| ≤ |V v ω - V u ω| + |N v ω - N u ω| := by
    rw [← he',← sub_sub]
    exact abs_sub ..
  have h₁ : |V v ω - V u ω| ≤ η/18 := hv i hi v hg
  have h₂ : |N v ω - N u ω| ≤ η/18 := hw i hi v hg
  linarith

theorem charge_sums (ht : s ≤ t) (hf : Integrable f (clock s t))
    (hc : ContinuousOn (fun u => V u ω) (Icc s t))
    (he : ∀ u ∈ Icc s t, C u ω = area f s u) :
    (∀ n, |sums s t (charge V C ω) n| ≤ 6 * variation f s t) ∧
    Tendsto (sums s t (charge V C ω)) atTop
      (𝓝 (area (fun q => ψ₂ (V q.toNNReal ω) * f q) s t)) := by
  have eq (n i : ℕ) (hi : i < 2^n) :
      charge V C ω (grid s t n i) (grid s t n (i+1)) =
      ψ₂ (V (grid s t n i) ω) * area f (grid s t n i) (grid s t n (i+1)) := by
    rw [charge,he _ (inside ht n hi),he _ (inside ht n hi.le),area_diff hf (inside ht n hi.le).1
      (ascending s t n (Nat.le_succ i)) (inside ht n hi).2]
  constructor
  · intro n
    apply sum_bound ht hf n
    intro i hi
    rw [eq n i hi,abs_mul,abs_of_nonneg (bounds _).2.1]
    exact mul_le_mul (bounds _).2.2 (integral_bound f _ _) (abs_nonneg _) (by norm_num)
  apply sum_limit ht hf (g := fun u => ψ₂ (V u ω)) (cont₂.comp_continuousOn hc)
  intro η hη
  filter_upwards with n
  intro i hi
  simp only [eq n i hi,sub_self,abs_zero]
  exact mul_nonneg hη.le (integral_nonneg fun _ => norm_nonneg _)

end SheTheorem.Linear.Ito
