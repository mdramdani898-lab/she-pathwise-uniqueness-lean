module
public import SheTheorem.DyadicInterpolation

public section
open TopologicalSpace MeasureTheory Filter Set Topology
open scoped NNReal
noncomputable section
namespace SheTheorem

private def horizon (n : ℕ) : ℝ≥0 := n+1

private def clock (n : ℕ) (t : ℝ≥0) : unitInterval :=
  ⟨min ((t:ℝ)/(n+1)) 1, le_min (by positivity) zero_le_one, min_le_right ..⟩

private theorem clock_physical {n : ℕ} {t : ℝ≥0} (ht : t ≤ horizon n) :
    horizon n * (clock n t).val.toNNReal = t := by
  have hp : (0:ℝ) < n+1 := by positivity
  have ht' : (t:ℝ) ≤ n+1 := by simpa [horizon] using (show (t:ℝ) ≤ (horizon n:ℝ) from ht)
  apply NNReal.eq
  simp [clock,horizon,min_eq_left ((div_le_one hp).2 ht'),
    max_eq_left (div_nonneg t.coe_nonneg hp.le)]
  field_simp

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ≥0 m} (W : WhiteNoise P F) (D : SpatialCell)

private def window (n : ℕ) (ω : Ω) : C(ℝ≥0,ℝ) where
  toFun t := cumulativeContinuousPath W D (horizon n) ω (clock n t)
  continuous_toFun := (cumulativeContinuousPath W D (horizon n) ω).continuous.comp
    (Continuous.subtype_mk (by fun_prop) _)

private theorem window_ae (n : ℕ) (t : ℝ≥0) (ht : t ≤ horizon n) :
    (fun ω => window W D n ω t) =ᵐ[P] W.cumulative D t := by
  simpa only [window, ContinuousMap.coe_mk, clock_physical ht] using
    cumulativeContinuousPath_ae W D (horizon n) (clock n t)

private def compatible (ω : Ω) := ∀ (n k : ℕ) (t : ℝ≥0), t ≤ horizon n → t ≤ horizon k →
  window W D n ω t = window W D k ω t

private theorem compatible_ae : ∀ᵐ ω ∂P, compatible W D ω := by
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro k
  let S := Iic (min (horizon n) (horizon k))
  let : Nonempty S := ⟨⟨0,show (0:ℝ≥0) ≤ min (horizon n) (horizon k) from bot_le⟩⟩
  have eq (t : S) := (window_ae W D n t (t.property.trans (min_le_left ..))).trans
    (window_ae W D k t (t.property.trans (min_le_right ..))).symm
  filter_upwards [ae_all_iff.mpr (fun i : ℕ => eq (denseSeq S i))] with ω he
  have hall := (denseRange_denseSeq S).equalizer
    ((window W D n ω).continuous.comp continuous_subtype_val)
    ((window W D k ω).continuous.comp continuous_subtype_val) (funext he)
  intro t hn hk
  exact congrFun hall (⟨t,le_min hn hk⟩ : S)

private def index (t : ℝ≥0) := ⌈t⌉₊

private theorem index_covers (t : ℝ≥0) : t < horizon (index t) :=
  (Nat.le_ceil t).trans_lt (lt_add_one _)

/-- Global cumulative noise; incompatible windows use the zero path. -/
def globalNoise (ω : Ω) (t : ℝ≥0) : ℝ := by
  classical
  exact if compatible W D ω then window W D (index t) ω t else 0

@[fun_prop] theorem globalNoise_continuous (ω : Ω) : Continuous (globalNoise W D ω) := by
  classical
  by_cases hg : compatible W D ω
  · apply continuous_iff_continuousAt.mpr
    intro t
    let n := index t
    apply (show ContinuousAt (window W D n ω) t from (window W D n ω).continuous.continuousAt).congr
    filter_upwards [gt_mem_nhds (index_covers t)] with u hu
    simp only [globalNoise,ite_eq_left hg]
    exact hg _ _ _ hu.le (index_covers u).le
  · change Continuous (fun t => globalNoise W D ω t)
    simpa [globalNoise,hg] using (continuous_const (y := (0:ℝ)) : Continuous (fun _ : ℝ≥0 => (0:ℝ)))

theorem globalNoise_ae (t : ℝ≥0) : (fun ω => globalNoise W D ω t) =ᵐ[P] W.cumulative D t := by
  filter_upwards [compatible_ae W D,window_ae W D (index t) t (index_covers t).le] with ω hg he
  simpa [globalNoise,hg] using he

theorem globalNoise_measurable [F.IsComplete P] (t : ℝ≥0) :
    Measurable[F t] (fun ω => globalNoise W D ω t) := by
  intro S hS
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P)
    ((W.past t (D.rectangle 0 t) (fun _ hp => hp.1.2)) hS)
  filter_upwards [globalNoise_ae W D t] with ω he
  exact show globalNoise W D ω t ∈ S ↔ W.cumulative D t ω ∈ S from by rw [he]

theorem globalNoise_zero_ae : (fun ω => globalNoise W D ω 0) =ᵐ[P] 0 := by
  filter_upwards [globalNoise_ae W D 0, W.rectangle_split_ae D (s := 0) le_rfl le_rfl] with ω he hs
  change globalNoise W D ω 0 = 0
  rw [he]
  unfold WhiteNoise.cumulative
  linarith

variable {n : ℕ} (G : ElementaryGrid n) (a : G.Data P F)

/-- A pathwise continuous version of the elementary grid integral stopped at a deterministic time. -/
def gridNoisePath (ω : Ω) (t : ℝ≥0) : ℝ :=
  ∑ i, ∑ j, (a i).coeff j ω *
    (globalNoise W ((a i).cell j) ω (min (G.right i) t) -
     globalNoise W ((a i).cell j) ω (min (G.left i) t))

theorem gridNoisePath_continuous (ω : Ω) : Continuous (gridNoisePath W G a ω) := by
  unfold gridNoisePath
  fun_prop (disch := exact globalNoise_continuous ..)

theorem gridNoisePath_ae (t : ℝ≥0) : (fun ω => gridNoisePath W G a ω t) =ᵐ[P]
    (G.clipped 0 t).integral (G.clippedData 0 t a) W := by
  classical
  have hcell (i : Fin n) (j : Fin (a i).count) :
      ∀ᵐ ω ∂P, globalNoise W ((a i).cell j) ω (min (G.right i) t) -
        globalNoise W ((a i).cell j) ω (min (G.left i) t) =
        W.value (((a i).cell j).rectangle (min (G.left i) t) (min (G.right i) t)) ω := by
    filter_upwards [globalNoise_ae W ((a i).cell j) (min (G.right i) t),
      globalNoise_ae W ((a i).cell j) (min (G.left i) t),
      W.rectangle_split_ae ((a i).cell j) (s := 0) (u := min (G.left i) t)
        (t := min (G.right i) t) bot_le (by gcongr; exact G.ordered i)] with ω hr hl he
    rw [hr,hl]
    unfold WhiteNoise.cumulative
    linarith
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hcell i)] with ω he
  apply Finset.sum_congr rfl
  intro i _
  by_cases hl : G.left i ≤ t
  · have hle : G.left i ≤ (G.clipped 0 t).left i := by simp [ElementaryGrid.clipped, min_eq_left hl]
    have hd : G.clippedData 0 t a i = ElementaryGrid.moveSlab (a i) hle := dite_eq_left hle
    rw [hd]
    unfold ElementarySlab.integral
    apply Finset.sum_congr rfl
    intro j _
    rw [he i j]
    simp [ElementaryGrid.moveSlab,blockIntegral,ElementaryGrid.clipped]
  · have htt := le_of_not_ge hl
    have hr := htt.trans (G.ordered i)
    have hle : ¬ G.left i ≤ (G.clipped 0 t).left i := by simpa [ElementaryGrid.clipped,min_eq_right htt] using hl
    have hd : G.clippedData 0 t a i = ElementaryGrid.emptySlab _ := dite_eq_right hle
    rw [hd]
    simp [ElementaryGrid.emptySlab,ElementarySlab.integral,
      min_eq_right htt,min_eq_right hr]
    exact (Finset.sum_eq_zero (fun j _ => Fin.elim0 j)).symm

end SheTheorem
