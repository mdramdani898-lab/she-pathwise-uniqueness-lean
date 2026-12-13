module
public import SheTheorem.ContinuedWeakL2

@[expose] public section
open Filter Topology MeasureTheory Set Real
open scoped NNReal
noncomputable section
namespace SheTheorem.TestMesh

variable {T : ℝ≥0} {q : ℝ}

def node (T : ℝ≥0) (n i : ℕ) := (T:ℝ) * i / ((n:ℝ)+1)

@[simp] theorem node_zero (T : ℝ≥0) (n : ℕ) : node T n 0 = 0 := by simp [node]
@[simp] theorem node_end (T : ℝ≥0) (n : ℕ) : node T n (n+1) = T := by
  simp only [node,Nat.cast_add,Nat.cast_one]; field_simp

theorem mono (T : ℝ≥0) (n : ℕ) : Monotone (node T n) := by
  intro i j hij
  unfold node
  gcongr

theorem nonneg (T : ℝ≥0) (n i : ℕ) : 0 ≤ node T n i := by unfold node; positivity

theorem le_end (T : ℝ≥0) (n : ℕ) {i : ℕ} (hi : i ≤ n+1) : node T n i ≤ T :=
  (mono T n hi).trans_eq (node_end T n)

theorem cover (T : ℝ≥0) (n : ℕ) (q : ℝ) :
    ∃ i, q ∈ Ioc (node T n i) (node T n (i+1)) ∨ q ∉ Ioc 0 (T:ℝ) := by
  by_cases h : q ∈ Ioc 0 (T:ℝ)
  · have he (m : ℕ) (hm : q ≤ node T n m) : ∃ i, q ∈ Ioc (node T n i) (node T n (i+1)) := by
      induction m with
      | zero => rw [node_zero] at hm; exact absurd hm h.1.not_ge
      | succ i ih =>
        rcases lt_or_ge (node T n i) q with hi|hi
        · exact ⟨i,hi,hm⟩
        exact ih hi
    obtain ⟨i,hi⟩ := he (n+1) (by rw [node_end]; exact h.2)
    exact ⟨i,Or.inl hi⟩
  exact ⟨0,Or.inr h⟩

open Classical in
def idx (T : ℝ≥0) (n : ℕ) (q : ℝ) := Nat.find (cover T n q)

theorem measurable_idx (T : ℝ≥0) (n : ℕ) : Measurable (idx T n) := by
  classical
  apply measurable_find (cover T n)
  exact fun _ => measurableSet_Ioc.union measurableSet_Ioc.compl

def left (T : ℝ≥0) (n : ℕ) (q : ℝ) := node T n (idx T n q)
def right (T : ℝ≥0) (n : ℕ) (q : ℝ) := node T n (idx T n q+1)

theorem measurable_left (T : ℝ≥0) (n : ℕ) : Measurable (left T n) :=
  (measurable_of_countable (node T n)).comp (measurable_idx T n)
theorem measurable_right (T : ℝ≥0) (n : ℕ) : Measurable (right T n) :=
  (measurable_of_countable (fun i => node T n (i+1))).comp (measurable_idx T n)

theorem bounds (n : ℕ) (hq : q ∈ Ioc 0 (T:ℝ)) :
    0 ≤ left T n q ∧ left T n q < q ∧ q ≤ right T n q ∧ right T n q ≤ T := by
  classical
  have h : q ∈ Ioc (left T n q) (right T n q) :=
    (Nat.find_spec (cover T n q)).resolve_right (not_not.mpr hq)
  refine ⟨nonneg _ _ _,h.1,h.2,le_end _ _ ?_⟩
  exact Nat.succ_le_of_lt (lt_of_not_ge fun hi =>
    h.1.not_ge (hq.2.trans ((node_end T n).symm.trans_le (mono T n hi))))

theorem cell (n : ℕ) {i : ℕ} (hi : i ≤ n)
    (hq : q ∈ Ioc (node T n i) (node T n (i+1))) :
    left T n q = node T n i ∧ right T n q = node T n (i+1) := by
  have h := bounds (T := T) n (q := q)
    ⟨(nonneg _ _ _).trans_lt hq.1,hq.2.trans (le_end T n (Nat.succ_le_succ hi))⟩
  have he : idx T n q = i := by
    rcases lt_trichotomy (idx T n q) i with h'|h'|h'
    · exact (hq.1.not_ge (h.2.2.1.trans (mono T n h'))).elim
    · exact h'
    · exact (h.2.1.not_ge (hq.2.trans (mono T n h'))).elim
  simp only [left,right,he,and_self]

theorem tendsto_ends (hq : q ∈ Ioc 0 (T:ℝ)) :
    Tendsto (fun n => left T n q) atTop (𝓝 q) ∧ Tendsto (fun n => right T n q) atTop (𝓝 q) := by
  have hd : Tendsto (fun n : ℕ => (T:ℝ) / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (a := (n:ℝ)) zero_le_one) tendsto_natCast_atTop_atTop)
  have he (n : ℕ) : right T n q - left T n q = (T:ℝ) / ((n:ℝ)+1) := by
    simp only [left,right,node,Nat.cast_add,Nat.cast_one]; ring
  constructor <;> apply tendsto_iff_dist_tendsto_zero.mpr <;>
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hd
  · rw [Real.dist_eq,abs_sub_comm,abs_of_pos (sub_pos.mpr (bounds n hq).2.1),← he]
    exact sub_le_sub_right (bounds n hq).2.2.1 _
  · rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (bounds n hq).2.2.1),← he]
    exact sub_le_sub_left (bounds n hq).2.1.le _

end SheTheorem.TestMesh
