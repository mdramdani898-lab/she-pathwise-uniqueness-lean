module
public import SheTheorem.BackwardDecay

@[expose] public section
open Topology Filter MeasureTheory Set Real
open scoped NNReal
noncomputable section
namespace SheTheorem.Backward
variable {T : ℝ≥0}

def bump : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
def χ : SmoothTest := ⟨bump,bump.contDiff,bump.hasCompactSupport⟩
def radius (n : ℕ) : PositiveExponent := ⟨(n:ℝ)+1,by positivity⟩
def cut (n : ℕ) := χ.rescale (radius n)
def tests (φ : SmoothTest) (T : ℝ≥0) (n : ℕ) := φ.backward (cut n) T

theorem cut_norm (n : ℕ) (x : ℝ) : ‖cut n x‖ ≤ 1 := by
  change ‖bump _‖ ≤ 1
  rw [Real.norm_of_nonneg bump.nonneg]
  exact bump.le_one

theorem cut_eventually (x : ℝ) : ∀ᶠ n in atTop, cut n x = 1 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop |x|)]
    with n hn
  apply bump.one_of_mem_closedBall
  change dist ((radius n).val⁻¹*x) 0 ≤ (1:ℝ)
  rw [dist_zero_right,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr (radius n).property),
    inv_mul_le_iff₀ (radius n).property,mul_one]
  exact hn.trans (le_add_of_nonneg_right zero_le_one)

def residual (φ : SmoothTest) (T : ℝ≥0) (n : ℕ) (q x : ℝ) :=
  (tests φ T n).dt q x + (1/2) * ((tests φ T n).slice q).second x

theorem residual_limit (φ : SmoothTest) (T : ℝ≥0) (q x : ℝ) :
    Tendsto (fun n => residual φ T n q x) atTop (𝓝 0) := by
  have h : Tendsto (fun n => (radius n).val⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (a := (n:ℝ)) zero_le_one)
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have h' (ψ : SmoothTest) : Tendsto (fun n => ψ ((radius n).val⁻¹*x)) atTop (𝓝 (ψ 0)) :=
    ψ.smooth.continuous.continuousAt.tendsto.comp (by simpa using h.mul_const x)
  simp only [residual,tests,cut,SmoothTest.backward_error]
  simpa using (((h.mul (h' χ.dx)).mul_const (φ.dx.flow (T-q) x)).add
    ((((h.pow 2).const_mul (1/2:ℝ)).mul (h' χ.dx.dx)).mul_const (φ.flow (T-q) x)))

theorem residual_bound (φ : SmoothTest) (T : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) :
    ∃ C : ℝ, ∀ n q, q ∈ Icc 0 (T:ℝ) → ∀ x, ‖residual φ T n q x‖ ≤ C * exp (-a*|x|) := by
  obtain ⟨M,_,hM⟩ := φ.exponential_tail T ha
  obtain ⟨N,_,hN⟩ := φ.dx.exponential_tail T ha
  obtain ⟨A,hA⟩ := χ.dx.compact.exists_bound_of_continuous χ.dx.smooth.continuous
  obtain ⟨B,hB⟩ := χ.dx.dx.compact.exists_bound_of_continuous χ.dx.dx.smooth.continuous
  have ha' := (norm_nonneg _).trans (hA 0)
  have hb' := (norm_nonneg _).trans (hB 0)
  refine ⟨A*N+B*M,?_⟩
  intro n q hq x
  have ht : (T:ℝ)-q ∈ Icc 0 (T:ℝ) := ⟨sub_nonneg.mpr hq.2,sub_le_self _ hq.1⟩
  have hr : ‖(radius n).val⁻¹‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (inv_pos.mpr (radius n).property).le]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  unfold residual tests cut
  rw [SmoothTest.backward_error,add_mul,mul_assoc A,mul_assoc B]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_mul,norm_mul]
    exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) hr).trans (hA _))
      (hN _ ht x) (norm_nonneg _) ha'
  · rw [norm_mul,norm_mul,norm_mul,norm_pow]
    have hz : ‖(1/2:ℝ)‖ * ‖(radius n).val⁻¹‖^2 ≤ 1 :=
      (mul_le_of_le_one_left (sq_nonneg _) (by norm_num : ‖(1/2:ℝ)‖ ≤ 1)).trans
        (pow_le_one₀ (norm_nonneg _) hr)
    exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) hz).trans (hB _))
      (hM _ ht x) (norm_nonneg _) hb'

theorem product_decay {g h : ℝ} {κ A B : ℝ} (x : ℝ)
    (hg : ‖g‖ ≤ A * exp (κ*|x|)) (hh : ‖h‖ ≤ B * exp (-(κ+1)*|x|)) :
    ‖g*h‖ ≤ A*B * exp (-1*|x|) := by
  rw [norm_mul]
  refine (mul_le_mul hg hh (norm_nonneg _) ((norm_nonneg _).trans hg)).trans_eq ?_
  rw [mul_mul_mul_comm,← exp_add,show κ*|x| + -(κ+1)*|x| = -1*|x| by ring]

end SheTheorem.Backward
