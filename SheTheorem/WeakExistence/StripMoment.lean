module
public import SheTheorem.WeakExistence.StripTail

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Strip
open Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ≥0} {Y : Site T → Ω → ℝ} {A μ : ℝ}

/-- Extend a finite-horizon field constantly in time past both endpoints. -/
def clamp (T : ℝ≥0) (z : Plane) : Site T :=
  (⟨min z.1.toNNReal T,min_le_right _ _⟩,z.2)

def place (q : Site T) : Plane := ((q.1.val:ℝ),q.2)
@[simp] theorem clamp_place (q : Site T) : clamp T (place q) = q := by
  ext <;> simp [clamp,place]; exact q.1.property

theorem mesh_le (n : ℕ) : mesh n ≤ 1 := by
  exact div_le_self zero_le_one (one_le_pow₀ (by norm_num))

private theorem mesh_power (n : ℕ) (k : ℕ) (hk : 0 < k) (hr : 1/2 ≤ root^k)
    {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ mesh n) : x ^ (1/(k:ℝ)) ≤ root^n := by
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hx _) (by unfold root; positivity)
    (Nat.ne_of_gt hk)).mp
  rw [← Real.rpow_mul_natCast hx,div_mul_cancel₀ _ (by positivity),Real.rpow_one,← pow_mul,
    Nat.mul_comm n k,pow_mul]
  refine hu.trans ?_
  simpa [mesh,div_pow] using pow_le_pow_left₀ (by norm_num) hr n

theorem clamp_modulus (T : ℝ≥0) {n : ℕ} {z y : Plane} (h : dist z y ≤ mesh n) :
    modulus (clamp T z) (clamp T y) ≤ 2 * root^n := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at h
  have ht : |((clamp T z).1.val:ℝ) - (clamp T y).1.val| ≤ mesh n := by
    simp only [clamp,NNReal.coe_min]
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le h.1
        (by simpa using ((abs_nonneg _).trans h.1)))
    · simpa using ((abs_nonneg _).trans h.1)
  have hs := mesh_power n 2 (by decide) (by norm_num [root]) (abs_nonneg _) h.2
  have hu := mesh_power n 4 (by decide) (by norm_num [root]) (abs_nonneg _) ht
  rw [two_mul]
  norm_num only [Nat.cast_ofNat] at hs hu
  exact add_le_add hs hu

def Increments (P : Measure Ω) (Y : Site T → Ω → ℝ) (A μ : ℝ) :=
  ∀ (j : ℝ) (p q : Site T), p.2 ∈ Icc j (j+1) → q.2 ∈ Icc j (j+1) →
    MemLp (fun ω => Y q ω - Y p ω) 10 P ∧
    lpNorm (fun ω => Y q ω - Y p ω) 10 P ≤ A * exp (μ*|j|) * modulus q p

/-- Moving the left endpoint to the smaller point costs at most exp(2μ).
In particular the spatial exponent is unchanged, uniformly in the horizon grid. -/
def cost (A μ : ℝ) (j : ℤ) := 2 * |A| * exp (2*μ) * exp (μ * |(j:ℝ)|)

theorem Increments.estimate (h : Increments P Y A μ) (hμ : 0 ≤ μ) :
    Estimate P (Y ∘ clamp T) (cost A μ) := by
  intro j n z y hz hd
  let b := min z.2 y.2
  have hx : |z.2-y.2| ≤ 1 := by
    rw [Prod.dist_eq] at hd
    exact ((le_max_right _ _).trans hd).trans (mesh_le n)
  have hy : y.2 ∈ Icc b (b+1) := by
    refine ⟨min_le_right _ _,?_⟩
    unfold b
    rw [← min_add_add_right,le_min_iff]
    constructor <;> linarith [(abs_le.mp hx).1]
  have hw : z.2 ∈ Icc b (b+1) := by
    refine ⟨min_le_left _ _,?_⟩
    unfold b
    rw [← min_add_add_right,le_min_iff]
    constructor <;> linarith [(abs_le.mp hx).2]
  have hb : |b| ≤ 2 + |(j:ℝ)| := by
    have hbj : |b-j| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp hz).1,(abs_le.mp hz).2,hw.1,hw.2]
    simpa using (abs_sub_le b (j:ℝ) 0).trans (add_le_add hbj le_rfl)
  obtain ⟨ha,he⟩ := h b (clamp T y) (clamp T z) hy hw
  refine ⟨ha,he.trans ?_⟩
  have hu : exp (μ*|b|) ≤ exp (μ*(2 + |(j:ℝ)|)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb hμ)
  have hm : 0 ≤ modulus (clamp T z) (clamp T y) := by unfold modulus; positivity
  refine (mul_le_mul (mul_le_mul (le_abs_self A) hu (exp_pos _).le (abs_nonneg _))
    (clamp_modulus T hd) hm (by positivity)).trans_eq ?_
  rw [mul_add,exp_add,mul_comm μ 2]
  unfold cost
  ring

end SheTheorem.Strip
