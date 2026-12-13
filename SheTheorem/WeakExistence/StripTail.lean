module
public import SheTheorem.WeakExistence.StripGrid

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Strip
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Plane → Ω → ℝ} {D : ℤ → ℝ} {L : ℝ}

def ratio : ℝ := 4 * (root / rate)^10
theorem ratio_lt : ratio < 1 := by norm_num [ratio,root,rate]
theorem ratio_nonneg : 0 ≤ ratio := by norm_num [ratio,root,rate]

/-- Local estimates are required only for nearby pairs, including those at the tile edges. -/
def Estimate (P : Measure Ω) (X : Plane → Ω → ℝ) (D : ℤ → ℝ) :=
  ∀ (j : ℤ) (n : ℕ) (z y : Plane), |z.2 - j| ≤ 1 → dist z y ≤ mesh n →
    MemLp (fun ω => X z ω - X y ω) 10 P ∧
    lpNorm (fun ω => X z ω - X y ω) 10 P ≤ D j * root^n

theorem Estimate.markov (h : Estimate P X D) (hL : 0 < L)
    (j : ℤ) (n : ℕ) (z y : Plane) (hz : |z.2 - j| ≤ 1) (hy : dist z y ≤ mesh n) :
    P {ω | L * rate^n < dist (X z ω) (X y ω)} ≤
      ENNReal.ofReal ((D j / L)^10 * ((root/rate)^10)^n) := by
  let Y ω := X z ω - X y ω
  obtain ⟨ha,hb⟩ := h j n z y hz hy
  have ha' : MemLp Y (↑(10:ℕ)) P := by simpa [Y] using ha
  have hr := rate_pos
  have hp : 0 < (L*rate^n)^10 := by positivity
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun ω => show 0 ≤ ‖Y ω‖ ^ 10 by positivity))
    ha'.integrable_norm_pow' ((L*rate^n)^10)
  rw [← Moments.norm_moment (n:=10) (by decide) ha'.aestronglyMeasurable] at hm
  norm_num only [Nat.cast_ofNat] at hm
  have hu := hm.trans (pow_le_pow_left₀ lpNorm_nonneg hb 10)
  refine (measure_mono (μ := P) (t := {ω | (L*rate^n)^10 ≤ ‖Y ω‖^10}) ?_).trans ?_
  · intro ω hw
    change L*rate^n < dist _ _ at hw
    rw [dist_eq_norm] at hw
    exact pow_le_pow_left₀ (by positivity) hw.le 10
  · rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    apply ENNReal.ofReal_le_ofReal
    refine ((le_div_iff₀' hp).mpr hu).trans_eq ?_
    rw [← div_pow, mul_div_mul_comm, ← div_pow, mul_pow, ← pow_mul, ← pow_mul,
      Nat.mul_comm n 10]

private theorem base_bound (j : ℤ) (n : ℕ) (i : Side n) :
    |pt n (base j n i) - j| ≤ 1 := by
  have hu : (i.val:ℝ) < 2*2^n := by exact_mod_cast i.isLt
  have hp : 0 < (2:ℝ)^n := by positivity
  unfold pt base
  push_cast
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith [(Nat.cast_nonneg (α:=ℝ) i.val)]

private theorem shift_bound (n : ℕ) (i : ℤ) (d : Fin 3) :
    dist (pt n i) (pt n (i + shift d)) ≤ mesh n := by
  have hd : (d.val:ℝ) < 3 := by exact_mod_cast d.isLt
  have hd' : (d.val:ℝ) ≤ 2 := by exact_mod_cast (show d.val ≤ 2 by omega)
  unfold pt mesh shift
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^n)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  push_cast
  rw [abs_le]
  constructor <;> linarith [(Nat.cast_nonneg (α:=ℝ) d.val)]

theorem Estimate.layer (h : Estimate P X D) (hL : 0 < L) (k j : ℤ) (n : ℕ) :
    P {ω | ¬ Good (fun z => X z ω) k j L n} ≤
    ENNReal.ofReal (36 * (D j/L)^10 * ratio^n) := by
  let A (e : Edge n) := {ω | L*rate^n < dist (X (left k j n e) ω) (X (right k j n e) ω)}
  have ha (e : Edge n) : P (A e) ≤
      ENNReal.ofReal ((D j/L)^10 * ((root/rate)^10)^n) :=
    h.markov hL j n _ _ (base_bound j n e.2.1)
      (max_le (shift_bound n _ _) (shift_bound n _ _))
  have hi : {ω | ¬ Good (fun z => X z ω) k j L n} ⊆ ⋃ e, A e := by
    intro ω hw
    simp only [mem_ofPred_eq,Good,not_forall,not_le] at hw
    exact mem_iUnion.mpr hw
  refine (measure_mono hi).trans ((measure_iUnion_fintype_le P A).trans
    ((Finset.sum_le_sum (fun e _ => ha e)).trans_eq ?_))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [Edge,Side,Fintype.card_prod,Fintype.card_fin,ratio,mul_pow]
  push_cast
  rw [show (4:ℝ)^n = (2^n)^2 by rw [← pow_mul,mul_comm n,pow_mul]; norm_num]
  ring


private theorem finite_geom {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (hl : r < 1) :
    (∑' n : ℕ, ENNReal.ofReal (c * r^n)) ≠ ∞ := by
  simp only [ENNReal.ofReal_mul hc, ENNReal.ofReal_pow hr, ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (tsum_geometric_lt_top.mpr (ENNReal.ofReal_lt_one.mpr hl)).ne

theorem Estimate.ae_continuous (h : Estimate P X D) :
    ∀ᵐ ω ∂P, Continuous (version (fun z => X z ω)) := by
  have ha (k j : ℤ) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, Good (fun z => X z ω) k j 1 n := by
    have hs := ne_top_of_le_ne_top
      (finite_geom (show 0 ≤ 36 * (D j / 1)^10 by positivity) ratio_nonneg ratio_lt)
      (tsum_le_tsum (h.layer zero_lt_one k j))
    filter_upwards [ae_eventually_notMem hs] with ω hw
    simpa using hw
  filter_upwards [ae_all_iff.mpr (fun k => ae_all_iff.mpr (ha k))] with ω hw
  exact continuous_version hw

theorem Estimate.modification (h : Estimate P X D) (z : Plane) :
    ∀ᵐ ω ∂P, version (fun y => X y ω) z = X z ω := by
  have hz : |z.2 - ↑⌊z.2⌋| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le z.2,Int.lt_floor_add_one z.2]
  have hm (n : ℕ) := h.markov zero_lt_one _ n z (snap n z) hz
    ((dist_comm _ _).trans_le (snap_dist n z))
  have hs := ne_top_of_le_ne_top (finite_geom (show 0 ≤ (D ⌊z.2⌋ / 1)^10 by positivity)
    (by norm_num [root,rate]) (by norm_num [root,rate])) (tsum_le_tsum hm)
  filter_upwards [ae_eventually_notMem hs] with ω hw
  apply Tendsto.limUnder_eq
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hw,rate_zero.eventually (gt_mem_nhds hε)] with n hn he
  simp only [not_lt,one_mul] at hn
  rw [dist_comm]
  exact hn.trans_lt he

/-- Quantitative tail for the full continuous modification's oscillation.
The coefficient D may depend on the spatial strip but not on the grid size. -/
theorem Estimate.oscillation (h : Estimate P X D) (hL : 0 < L) (k j : ℤ) :
    P {ω | ∃ (n : ℕ) (z y : Plane), z ∈ tile k j ∧ y ∈ tile k j ∧ dist z y ≤ mesh n ∧
      199 * L * rate^n < dist (version (fun p => X p ω) z) (version (fun p => X p ω) y)} ≤
    ENNReal.ofReal (36 * (D j/L)^10) * (∑' n : ℕ, ENNReal.ofReal ratio ^ n) := by
  let A (n : ℕ) := {ω | ¬ Good (fun z => X z ω) k j L n}
  refine le_trans (b := P (⋃ n, A n)) (measure_mono ?_)
    ((measure_iUnion_le A).trans ((tsum_le_tsum (h.layer hL k j)).trans_eq ?_))
  · rintro ω ⟨n,z,y,hz,hy,hd,hu⟩
    by_contra hn
    exact hu.not_ge (grid_modulus hz hy hd fun m _ => by
      by_contra hbad
      exact hn (mem_iUnion.mpr ⟨m,hbad⟩))
  · simp only [ENNReal.ofReal_mul (show 0 ≤ 36 * (D j/L)^10 by positivity),
      ENNReal.ofReal_pow ratio_nonneg, ENNReal.tsum_mul_left]

end SheTheorem.Strip
