module

public import SheTheorem.FiniteElementaryIntegral
public import SheTheorem.NoiseRefinement
import Mathlib.Data.Finset.Sort

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Classical

namespace SheTheorem.ElementaryGrid

variable {n k : ℕ} (G : ElementaryGrid n)

/-- All endpoints, with duplicates removed. -/
def endpoints : Finset ℝ≥0 := Finset.univ.image G.left ∪ Finset.univ.image G.right

/-- Grid ending at each sorted boundary; start the first interval at zero. -/
def boundaryGrid (S : Finset ℝ≥0) : ElementaryGrid S.card where
  right := S.orderEmbOfFin rfl
  left i := (S.filter (· < S.orderEmbOfFin rfl i)).sup id
  ordered _ := Finset.sup_le fun _ he => (Finset.mem_filter.mp he).2.le
  separated i _ hij := Finset.le_sup (f := id) (Finset.mem_filter.mpr
    ⟨S.orderEmbOfFin_mem rfl i, (S.orderEmbOfFin rfl).strictMono hij⟩)

private theorem left_mem (i) : G.left i ∈ G.endpoints :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
private theorem right_mem (i) : G.right i ∈ G.endpoints :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

def slot (R : ElementaryGrid k) (i : Fin n) (j : Fin k) : Prop :=
  R.right j ∈ Ioc (G.left i) (G.right i)

private theorem slot_unique (R : ElementaryGrid k) {i l j}
    (hi : G.slot R i j) (hl : G.slot R l j) : i = l := by
  rcases lt_trichotomy i l with h | h | h
  · exact False.elim (not_lt_of_ge (hi.2.trans (G.separated i l h)) hl.1)
  · exact h
  · exact False.elim (not_lt_of_ge (hl.2.trans (G.separated l i h)) hi.1)

/-- Lower endpoints increase when a nonempty source interval owns a refined cell. -/
theorem start_le {S : Finset ℝ≥0} (hS : G.endpoints ⊆ S) {i j}
    (h : G.slot (boundaryGrid S) i j) : G.left i ≤ (boundaryGrid S).left j :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hS (G.left_mem i), h.1⟩)

/-- Cover each original interval exactly by its assigned cells. -/
private theorem cover {S : Finset ℝ≥0} (hS : G.endpoints ⊆ S) (i : Fin n) (q : ℝ) :
    q ∈ Ioc (G.left i : ℝ) (G.right i : ℝ) ↔ ∃ j, G.slot (boundaryGrid S) i j ∧
      q ∈ Ioc ((boundaryGrid S).left j : ℝ) ((boundaryGrid S).right j : ℝ) := by
  constructor
  · intro hq
    let T := S.filter fun b : ℝ≥0 => q ≤ (b : ℝ)
    have hn : T.Nonempty := ⟨G.right i, Finset.mem_filter.mpr ⟨hS (G.right_mem i), hq.2⟩⟩
    let b := T.min' hn
    have hb : b ∈ T := Finset.min'_mem _ _
    obtain ⟨hbS, hqb⟩ := Finset.mem_filter.mp hb
    let j := (S.orderIsoOfFin rfl).symm ⟨b, hbS⟩
    have hj : (boundaryGrid S).right j = b := by
      change ((S.orderIsoOfFin rfl) j).val = b
      simp [j]
    refine ⟨j, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hj]
      exact hq.1.trans_le hqb
    · rw [hj]
      exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hS (G.right_mem i), hq.2⟩)
    · have hpos : 0 < q := (G.left i).property.trans_lt hq.1
      have hle : (boundaryGrid S).left j < q.toNNReal := by
        apply (Finset.sup_lt_iff (show (0 : ℝ≥0) < q.toNNReal by positivity)).mpr
        intro x hx
        obtain ⟨hxS, hxb⟩ := Finset.mem_filter.mp hx
        change x < (boundaryGrid S).right j at hxb
        rw [hj] at hxb
        have hxq : (x : ℝ) < q := lt_of_not_ge fun hx =>
          (not_le_of_gt hxb) (Finset.min'_le T _ (Finset.mem_filter.mpr ⟨hxS, hx⟩))
        exact_mod_cast (show (x : ℝ) < (q.toNNReal : ℝ) by simpa [Real.coe_toNNReal q hpos.le] using hxq)
      exact (show (((boundaryGrid S).left j : ℝ≥0) : ℝ) < (q.toNNReal : ℝ) from hle).trans_le
        (Real.coe_toNNReal q hpos.le).le
    · rwa [hj]
  · rintro ⟨j, hj, hq⟩
    exact ⟨lt_of_le_of_lt (show (G.left i : ℝ) ≤ ((boundaryGrid S).left j : ℝ) from G.start_le hS hj) hq.1,
      hq.2.trans hj.2⟩


variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 m}

def moveSlab {s u : ℝ≥0} (a : ElementarySlab P F s) (h : s ≤ u) : ElementarySlab P F u :=
  ⟨a.count, a.cell, a.coeff, fun j => (a.measurable j).mono (F.mono h) le_rfl, a.squareIntegrable⟩

def emptySlab (s : ℝ≥0) : ElementarySlab P F s :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- Keep the original coefficient on an owned cell, and use the empty sum in a gap. -/
def transfer {S : Finset ℝ≥0} (hS : G.endpoints ⊆ S) (a : G.Data P F) :
    (boundaryGrid S).Data P F := by
  classical
  exact fun j => if h : ∃ i, G.slot (boundaryGrid S) i j then
    moveSlab (a h.choose) (G.start_le hS h.choose_spec) else emptySlab _

private theorem transfer_of_slot {S : Finset ℝ≥0} (hS : G.endpoints ⊆ S) (a : G.Data P F)
    {i j} (h : G.slot (boundaryGrid S) i j) :
    G.transfer hS a j = moveSlab (a i) (G.start_le hS h) := by
  classical
  have he : ∃ i, G.slot (boundaryGrid S) i j := ⟨i, h⟩
  simp only [transfer, dite_eq_left he]
  have heq := G.slot_unique _ he.choose_spec h
  subst i
  rfl

theorem field_transfer {S : Finset ℝ≥0} (hS : G.endpoints ⊆ S) (a : G.Data P F)
    (q : ℝ) (ω : Ω) (x : ℝ) :
    (boundaryGrid S).field (G.transfer hS a) q ω x = G.field a q ω x := by
  classical
  let R := boundaryGrid S
  by_cases h : ∃ i, q ∈ Ioc (G.left i : ℝ) (G.right i : ℝ)
  · obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj, hq⟩ := (G.cover hS i q).mp hi
    rw [field_of_mem _ _ hq, G.transfer_of_slot hS a hj, G.field_of_mem a hi]
    rfl
  · have hn (i) : q ∉ Ioc (G.left i : ℝ) (G.right i : ℝ) := fun hi => h ⟨i, hi⟩
    unfold field
    simp only [indicator_of_notMem (hn _), Finset.sum_const_zero]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : q ∈ Ioc (R.left j : ℝ) (R.right j : ℝ)
    · have hnone : ¬ ∃ i, G.slot R i j :=
        fun ⟨i, hi⟩ => hn i ((G.cover hS i q).mpr ⟨j, hi, hj⟩)
      rw [indicator_of_mem hj]
      have hemp : G.transfer hS a j = emptySlab _ := dite_eq_right hnone
      rw [hemp]
      exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
    · exact indicator_of_notMem hj _

variable [IsProbabilityMeasure P]

/-- Split a noise rectangle into the selected pieces, including the empty union. -/
private theorem split_cell {S : Finset ℝ≥0} (hS : G.endpoints ⊆ S) (W : WhiteNoise P F)
    (D : SpatialCell) (i : Fin n) :
    ∀ᵐ ω ∂P, W.value (D.rectangle (G.left i) (G.right i)) ω =
      ∑ j ∈ Finset.univ.filter (G.slot (boundaryGrid S) i),
        W.value (D.rectangle ((boundaryGrid S).left j) ((boundaryGrid S).right j)) ω := by
  classical
  let R := boundaryGrid S
  let J := Finset.univ.filter (G.slot R i)
  let A := fun j => D.rectangle (R.left j) (R.right j)
  have hd : (J : Set (Fin S.card)).PairwiseDisjoint fun j => (A j).carrier := by
    intro j _ l _ hne
    apply Set.disjoint_left.mpr
    intro p hj hl
    rcases lt_or_gt_of_ne hne with h | h
    · exact (not_lt_of_ge (hj.1.2.trans (R.separated j l h))) hl.1.1
    · exact (not_lt_of_ge (hl.1.2.trans (R.separated l j h))) hj.1.1
  have he : WhiteNoise.unionIndex J A = D.rectangle (G.left i) (G.right i) := by
    have hc : (WhiteNoise.unionIndex J A).carrier = (D.rectangle (G.left i) (G.right i)).carrier := by
      ext p
      change (p ∈ ⋃ j ∈ J, (A j).carrier) ↔ _
      rw [mem_iUnion₂]
      constructor
      · rintro ⟨j, hj, hq, hx⟩
        exact ⟨(G.cover hS i p.1).mpr ⟨j, (Finset.mem_filter.mp hj).2, hq⟩, hx⟩
      · rintro ⟨hq, hx⟩
        obtain ⟨j, hj, hq'⟩ := (G.cover hS i p.1).mp hq
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hq', hx⟩
    cases hu : WhiteNoise.unionIndex J A
    cases hr : D.rectangle (G.left i) (G.right i)
    rw [hu, hr] at hc
    congr 1
  exact he ▸ W.value_finset_union_ae J A hd


/-- Transferring to a boundary refinement preserves the stochastic integral almost surely. -/
theorem integral_transfer {S : Finset ℝ≥0} (hS : G.endpoints ⊆ S) (a : G.Data P F)
    (W : WhiteNoise P F) :
    G.integral a W =ᵐ[P] (boundaryGrid S).integral (G.transfer hS a) W := by
  classical
  let R := boundaryGrid S
  let piece := fun (i : Fin n) (j : Fin S.card) (ω : Ω) =>
    ∑ d, blockIntegral W ((a i).cell d) (R.left j) (R.right j) ((a i).coeff d) ω
  have hwhole (i : Fin n) : ∀ᵐ ω ∂P, (a i).integral W (G.right i) ω =
      ∑ j, if G.slot R i j then piece i j ω else 0 := by
    have ha := eventually_countable_forall.mpr fun d => G.split_cell hS W ((a i).cell d) i
    filter_upwards [ha] with ω hω
    unfold ElementarySlab.integral
    simp only [blockIntegral, hω, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_filter]
    rfl
  have hfine (j : Fin S.card) (ω : Ω) : (G.transfer hS a j).integral W (R.right j) ω =
      ∑ i, if G.slot R i j then piece i j ω else 0 := by
    by_cases he : ∃ i, G.slot R i j
    · obtain ⟨i, hi⟩ := he
      rw [G.transfer_of_slot hS a hi, Finset.sum_eq_single i]
      · simp only [ite_eq_left hi]
        rfl
      · intro l _ hli
        exact ite_eq_right fun hl => hli (G.slot_unique R hl hi)
      · simp
    · have hemp : G.transfer hS a j = emptySlab _ := dite_eq_right he
      rw [hemp]
      have hn (i) : ¬ G.slot R i j := fun hi => he ⟨i, hi⟩
      simp only [ite_eq_right (hn _), Finset.sum_const_zero]
      exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
  filter_upwards [eventually_countable_forall.mpr hwhole] with ω hω
  calc
    _ = ∑ i, ∑ j, if G.slot R i j then piece i j ω else 0 :=
      Finset.sum_congr rfl fun i _ => hω i
    _ = ∑ j, ∑ i, if G.slot R i j then piece i j ω else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => (hfine j ω).symm

/-- Equality of the represented L² fields suffices for arbitrary finite grids. -/
theorem integral_congr_grids (H : ElementaryGrid k) (a : G.Data P F) (b : H.Data P F)
    (W : WhiteNoise P F)
    (hab : G.productField a =ᵐ[volume.prod (P.prod volume)] H.productField b) :
    G.integral a W =ᵐ[P] H.integral b W := by
  let S := G.endpoints ∪ H.endpoints
  have hg : G.endpoints ⊆ S := Finset.subset_union_left
  have hh : H.endpoints ⊆ S := Finset.subset_union_right
  have he := (boundaryGrid S).integral_congr_productField (G.transfer hg a) (H.transfer hh b) W
  apply (G.integral_transfer hg a W).trans
  apply EventuallyEq.trans _ (H.integral_transfer hh b W).symm
  apply he
  filter_upwards [hab] with z hz
  exact (G.field_transfer hg a _ _ _).trans (hz.trans (H.field_transfer hh b _ _ _).symm)

/-- The grid-independent result in the quotient space L²(P). -/
theorem toLp_integral_congr_grids (H : ElementaryGrid k) (a : G.Data P F) (b : H.Data P F)
    (W : WhiteNoise P F)
    (hab : G.productField a =ᵐ[volume.prod (P.prod volume)] H.productField b) :
    (G.memLp_integral a W).toLp (G.integral a W) =
      (H.memLp_integral b W).toLp (H.integral b W) :=
  MemLp.toLp_congr _ _ (G.integral_congr_grids H a b W hab)

end SheTheorem.ElementaryGrid
