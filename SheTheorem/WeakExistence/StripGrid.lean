module
public import SheTheorem.WeakExistence.RegularizedIncrements
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Strip

abbrev Plane := ℝ × ℝ
def mesh (n : ℕ) := 1 / (2:ℝ)^n
def rate : ℝ := 99/100
def root : ℝ := 17/20
theorem rate_pos : 0 < rate := by norm_num [rate]
theorem rate_zero : Tendsto (fun n : ℕ => rate^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one rate_pos.le (by norm_num [rate])

def idx (n : ℕ) (x : ℝ) := ⌊x * (2:ℝ)^n⌋
def pt (n : ℕ) (i : ℤ) := (i:ℝ) / 2^n
def node (n : ℕ) (i l : ℤ) : Plane := (pt n i, pt n l)
def snap (n : ℕ) (z : Plane) := node n (idx n z.1) (idx n z.2)

theorem pt_bounds (n : ℕ) (x : ℝ) :
    x - mesh n ≤ pt n (idx n x) ∧ pt n (idx n x) ≤ x := by
  unfold pt idx mesh
  refine ⟨(le_div_iff₀ (by positivity)).2 ?_,(div_le_iff₀ (by positivity)).2 (Int.floor_le _)⟩
  rw [sub_mul,div_mul_cancel₀ _ (by positivity)]
  linarith [Int.lt_floor_add_one (x*2^n)]

theorem snap_dist (n : ℕ) (z : Plane) : dist (snap n z) z ≤ mesh n := by
  have h (x : ℝ) : dist (pt n (idx n x)) x ≤ mesh n := by
    rw [Real.dist_eq, abs_le]
    have := pt_bounds n x
    have : 0 < mesh n := by unfold mesh; positivity
    constructor <;> linarith
  exact max_le (h z.1) (h z.2)

def tile (k j : ℤ) := Ioo ((k:ℝ)-1) (k+1) ×ˢ Ioo ((j:ℝ)-1) (j+1)
theorem in_tile (z : Plane) : z ∈ tile ⌊z.1⌋ ⌊z.2⌋ := by
  exact ⟨⟨by linarith [Int.floor_le z.1],Int.lt_floor_add_one _⟩,
    ⟨by linarith [Int.floor_le z.2],Int.lt_floor_add_one _⟩⟩

abbrev Side (n : ℕ) := Fin (2*2^n)
def base (k : ℤ) (n : ℕ) (i : Side n) : ℤ := (k-1)*2^n + i.val
def shift (d : Fin 3) : ℤ := (d.val : ℤ) - 1

theorem base_exists {x : ℝ} {k : ℤ} (hx : x ∈ Ioo ((k:ℝ)-1) (k+1)) (n : ℕ) :
    ∃ i : Side n, idx n x = base k n i := by
  have hl : (k-1)*2^n ≤ idx n x := by
    apply Int.le_floor.mpr
    push_cast
    exact mul_le_mul_of_nonneg_right hx.1.le (by positivity)
  have hr : idx n x < (k+1)*2^n := by
    apply Int.floor_lt.mpr
    push_cast
    exact mul_lt_mul_of_pos_right hx.2 (by positivity)
  have hr' : idx n x - (k-1)*2^n < 2*(2:ℤ)^n := by linarith
  refine ⟨⟨(idx n x - (k-1)*2^n).toNat, ?_⟩, ?_⟩
  · rw [Int.toNat_lt (by positivity)]
    exact_mod_cast hr'
  · simp only [base,Int.toNat_of_nonneg (sub_nonneg.mpr hl)]
    ring

private theorem shift_exists {a b : ℤ} (ha : a-1 ≤ b) (hb : b ≤ a+1) :
    ∃ d : Fin 3, b = a + shift d := by
  by_cases h : b < a
  · exact ⟨0,by norm_num [shift]; omega⟩
  by_cases e : b = a
  · exact ⟨1,by simp [shift,e]⟩
  exact ⟨2,by norm_num [shift]; omega⟩

theorem idx_near {x y : ℝ} {n : ℕ} (h : dist x y ≤ mesh n) :
    ∃ d : Fin 3, idx n y = idx n x + shift d := by
  rw [Real.dist_eq,abs_le] at h
  have h₁ := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^n)).mp h.2
  have h₂ := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^n)).mp (neg_le.mp h.1)
  apply shift_exists
  · apply Int.le_floor.mpr
    unfold idx
    push_cast
    linarith [Int.floor_le (x*2^n)]
  · apply Int.lt_add_one_iff.mp
    apply Int.floor_lt.mpr
    unfold idx
    push_cast
    linarith [Int.lt_floor_add_one (x*2^n)]

theorem idx_parent (n : ℕ) (x : ℝ) :
    ∃ d : Fin 3, pt n (idx n x) = pt (n+1) (idx (n+1) x + shift d) := by
  have h₁ : 2 * idx n x ≤ idx (n+1) x := by
    apply Int.le_floor.mpr
    unfold idx
    push_cast
    rw [pow_succ]
    linarith [Int.floor_le (x*2^n)]
  have h₂ : idx (n+1) x < 2 * idx n x + 2 := by
    apply Int.floor_lt.mpr
    unfold idx
    push_cast
    rw [pow_succ]
    linarith [Int.lt_floor_add_one (x*2^n)]
  obtain ⟨d,hd⟩ := shift_exists (a := idx (n+1) x) (b := 2*idx n x) (by omega) (by omega)
  refine ⟨d,?_⟩
  rw [← hd]
  unfold pt
  push_cast
  rw [pow_succ]
  field_simp

abbrev Edge (n : ℕ) := Side n × Side n × Fin 3 × Fin 3
def left (k j : ℤ) (n : ℕ) (e : Edge n) :=
  node n (base k n e.1) (base j n e.2.1)
def right (k j : ℤ) (n : ℕ) (e : Edge n) :=
  node n (base k n e.1 + shift e.2.2.1) (base j n e.2.1 + shift e.2.2.2)

def Good (X : Plane → ℝ) (k j : ℤ) (L : ℝ) (n : ℕ) :=
  ∀ e : Edge n, dist (X (left k j n e)) (X (right k j n e)) ≤ L * rate^n

variable {X : Plane → ℝ} {k j : ℤ} {L : ℝ} {n : ℕ} {z y : Plane}

theorem Good.near (g : Good X k j L n) (hz : z ∈ tile k j) (h : dist z y ≤ mesh n) :
    dist (X (snap n z)) (X (snap n y)) ≤ L * rate^n := by
  obtain ⟨i,hi⟩ := base_exists hz.1 n
  obtain ⟨l,hl⟩ := base_exists hz.2 n
  obtain ⟨d,hd⟩ := idx_near (le_trans (le_max_left _ _) h)
  obtain ⟨b,hb⟩ := idx_near (le_trans (le_max_right _ _) h)
  unfold snap
  rw [hd,hb,hi,hl]
  exact g (i,l,d,b)

theorem Good.parent (g : Good X k j L (n+1)) (hz : z ∈ tile k j) :
    dist (X (snap (n+1) z)) (X (snap n z)) ≤ L * rate^(n+1) := by
  obtain ⟨i,hi⟩ := base_exists hz.1 (n+1)
  obtain ⟨l,hl⟩ := base_exists hz.2 (n+1)
  obtain ⟨d,hd⟩ := idx_parent n z.1
  obtain ⟨b,hb⟩ := idx_parent n z.2
  unfold snap node
  rw [hd,hb,hi,hl]
  exact g (i,l,d,b)


def version (X : Plane → ℝ) (z : Plane) : ℝ := limUnder atTop (fun n => X (snap n z))

theorem grid_tail (hz : z ∈ tile k j) (g : ∀ m ≥ n, Good X k j L m) :
    dist (X (snap n z)) (version X z) ≤ 99 * L * rate^n := by
  let u (m : ℕ) := X (snap (m+n) z)
  have hd (m : ℕ) : dist (u m) (u (m+1)) ≤ (L * rate^(n+1)) * rate^m := by
    unfold u
    rw [show m+1+n = m+n+1 by omega,dist_comm]
    refine ((g (m+n+1) (by omega)).parent hz).trans_eq ?_
    rw [show m+n+1 = n+1+m by omega,pow_add rate (n+1),mul_assoc]
  have hr : rate < 1 := by norm_num [rate]
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hr hd)
  have hv : version X z = a := ((tendsto_add_atTop_iff_nat n).mp
    (show Tendsto (fun m => X (snap (m+n) z)) atTop (𝓝 a) from ha)).limUnder_eq
  rw [hv]
  have hb := dist_le_of_le_geometric_of_tendsto₀ _ _ hr hd ha
  simp only [u,zero_add] at hb
  refine hb.trans_eq ?_
  rw [pow_succ]
  unfold rate
  ring

/-- Uniform spatial-temporal modulus on a tile. No continuity hypothesis on X. -/
theorem grid_modulus (hz : z ∈ tile k j) (hy : y ∈ tile k j) (h : dist z y ≤ mesh n)
    (g : ∀ m ≥ n, Good X k j L m) :
    dist (version X z) (version X y) ≤ 199 * L * rate^n := by
  have ht := (g n le_rfl).near hz h
  have hz' := grid_tail hz g
  have hy' := grid_tail hy g
  linarith [dist_triangle (version X z) (X (snap n z)) (version X y),
    dist_triangle (X (snap n z)) (X (snap n y)) (version X y),
    dist_comm (X (snap n z)) (version X z)]

theorem continuous_version (h : ∀ k j : ℤ, ∀ᶠ n in atTop, Good X k j L n) :
    Continuous (version X) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hz := in_tile z
  have ht : tile ⌊z.1⌋ ⌊z.2⌋ ∈ 𝓝 z := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h ⌊z.1⌋ ⌊z.2⌋)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hm : Tendsto (fun n : ℕ => 199 * L * rate^n) atTop (𝓝 0) := by
    simpa using rate_zero.const_mul (199*L)
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop N).and (hm.eventually (gt_mem_nhds hε))).exists
  filter_upwards [ht,Metric.ball_mem_nhds z (show 0 < mesh n by unfold mesh; positivity)]
    with y hy hd
  exact (grid_modulus hy hz (Metric.mem_ball.mp hd).le
    (fun m hm => hN m (hn.trans hm))).trans_lt he

end SheTheorem.Strip
