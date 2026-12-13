module
public import SheTheorem.IntegralUpTo
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
public import Mathlib.Probability.Martingale.Basic

@[expose] public section
open MeasureTheory Set
open scoped NNReal
noncomputable section
namespace SheTheorem
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ≥0 m} {n : ℕ} (G : ElementaryGrid n)

theorem ElementaryGrid.measurable_integral_of_right_le (a : G.Data P F) (W : WhiteNoise P F)
    {t : ℝ≥0} (ht : ∀ i, G.right i ≤ t) : Measurable[F t] (G.integral a W) := by
  apply Finset.measurable_fun_sum
  intro i _
  apply Finset.measurable_fun_sum
  intro j _
  exact (((a i).measurable j).mono (F.mono ((G.ordered i).trans (ht i))) le_rfl).mul
    (W.past t _ fun p hp => hp.1.2.trans (show (G.right i : ℝ) ≤ t from ht i))

theorem ElementaryGrid.setIntegral_eq_zero_of_le_left (a : G.Data P F) (W : WhiteNoise P F)
    {s : ℝ≥0} (hs : ∀ i, s ≤ G.left i) {A : Set Ω} (hA : MeasurableSet[F s] A) :
    ∫ ω in A, G.integral a W ω ∂P = 0 := by
  unfold ElementaryGrid.integral
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i _
    unfold ElementarySlab.integral
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro j _
      rw [← integral_indicator (F.le s _ hA)]
      have h := blockIntegral_centered W ((a i).cell j) (G.left i) (G.right i)
        (((a i).measurable j).indicator (F.mono (hs i) _ hA))
        (((a i).squareIntegrable j).indicator (F.le s _ hA).nullMeasurableSet)
      convert h using 2
      funext ω
      by_cases hm : ω ∈ A <;> simp [hm,blockIntegral]
    · exact fun j _ => ((blockIntegral_isometry W _ (G.ordered i) ((a i).measurable j)
        ((a i).squareIntegrable j)).1.integrable (by norm_num)).integrableOn
  · exact fun i _ => (((a i).memLp_integral W (G.ordered i)).integrable (by norm_num)).integrableOn

namespace ElementaryGrid
/-- Clamp both endpoints to the deterministic integration window. -/
def clipped (s t : ℝ≥0) : ElementaryGrid n where
  left i := max s (min (G.left i) t)
  right i := max s (min (G.right i) t)
  ordered i := by gcongr; exact G.ordered i
  separated i j hij := by gcongr; exact G.separated i j hij

def clippedData (s t : ℝ≥0) (a : G.Data P F) : (G.clipped s t).Data P F :=
  fun i => if h : G.left i ≤ (G.clipped s t).left i then moveSlab (a i) h else emptySlab _

omit [IsProbabilityMeasure P] in
theorem clipped_field (s t : ℝ≥0) (hst : s ≤ t) (a : G.Data P F) (q : ℝ) (ω : Ω) (x : ℝ) :
    (G.clipped s t).field (G.clippedData s t a) q ω x =
      (Ioc (s : ℝ) (t : ℝ)).indicator (fun _ => G.field a q ω x) q := by
  classical
  by_cases hq : q ∈ Ioc (s : ℝ) (t : ℝ)
  · rw [indicator_of_mem hq]
    apply Finset.sum_congr rfl
    intro i _
    have hq1 := hq.1
    have hq2 := hq.2
    by_cases hl : G.left i ≤ t
    · have hm : G.left i ≤ (G.clipped s t).left i := by simp [clipped, min_eq_left hl]
      have hlr : (G.left i : ℝ) ≤ t := hl
      by_cases hi : q ∈ Ioc (G.left i : ℝ) (G.right i : ℝ)
      · have hh : q ∈ Ioc ((G.clipped s t).left i : ℝ) ((G.clipped s t).right i : ℝ) := by
          simp only [clipped, NNReal.coe_max, NNReal.coe_min, mem_Ioc] at *
          grind
        simp only [indicator_of_mem hh, indicator_of_mem hi, clippedData, dite_eq_left hm]
        rfl
      · have hh : q ∉ Ioc ((G.clipped s t).left i : ℝ) ((G.clipped s t).right i : ℝ) := by
          simp only [clipped, NNReal.coe_max, NNReal.coe_min, mem_Ioc] at *
          grind
        simp [hh,hi]
    · have hr : t ≤ G.right i := (le_of_not_ge hl).trans (G.ordered i)
      have hnot : q ∉ Ioc (G.left i : ℝ) (G.right i : ℝ) := fun h =>
        hl (show (G.left i : ℝ) ≤ t from h.1.le.trans hq2)
      simp [clipped, min_eq_right (le_of_not_ge hl), min_eq_right hr, hnot]
  · rw [indicator_of_notMem hq]
    apply Finset.sum_eq_zero
    intro i _
    apply indicator_of_notMem
    simp only [clipped, NNReal.coe_max, NNReal.coe_min, mem_Ioc] at *
    have : (s : ℝ) ≤ t := hst
    grind

end ElementaryGrid
open Filter Topology
variable {H : ℝ≥0 → Ω → ℝ → ℝ} (W : WhiteNoise P F)
variable (h : PredictableField F H) (hf : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume)))

/-- Approximate a windowed stochastic integral by grids entirely contained in that window. -/
theorem exists_window_grid_limit (s t : ℝ≥0) (hst : s ≤ t) :
    ∃ r : ℕ → GridRep P F, (∀ k i, s ≤ (r k).grid.left i ∧ (r k).grid.right i ≤ t) ∧
      Tendsto (fun k => (r k).value W) atTop
        (𝓝 (predictableIntegral W (h.timeWindow s t) (timeWindow_memLp hf s t))) := by
  have hx := h.mem_closure hf
  change hf.toLp _ ∈ closure (Set.range (GridRep.field (P := P) (F := F))) at hx
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hx
  choose a ha using hu
  let r (k : ℕ) : GridRep P F := ⟨(a k).count, (a k).grid.clipped s t,
    (a k).grid.clippedData s t (a k).data⟩
  refine ⟨r, fun k i => ⟨le_max_left .., max_le hst (min_le_right ..)⟩, ?_⟩
  let B := {p : ℝ × Ω × ℝ | p.1 ∈ Ioc (s : ℝ) (t : ℝ)}
  have hm : MeasurableSet B := measurable_fst measurableSet_Ioc
  have eqk (k) : (r k).grid.productField (r k).data =
      B.indicator ((a k).grid.productField (a k).data) := by
    funext p
    exact (a k).grid.clipped_field s t hst (a k).data p.1 p.2.1 p.2.2
  have eqH : zeroExtendField (timeWindow s t H) = B.indicator (zeroExtendField H) := by
    funext p
    by_cases hp : 0 ≤ p.1
    · have he : p.1.toNNReal ∈ Ioc s t ↔ p.1 ∈ Ioc (s : ℝ) (t : ℝ) := by
        simp only [mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hp]
      simp [B, Set.indicator, zeroExtendField, timeWindow, hp, he]
    · simp [B, indicator, zeroExtendField, hp]
  have hu' : Tendsto (fun k => (a k).field) atTop (𝓝 (hf.toLp _)) := by simpa only [ha] using hlim
  have hl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun k => (a k).grid.field_memLp (a k).data)
    _ hf).mp hu'
  have hclip : Tendsto (fun k => (r k).field) atTop (𝓝 ((timeWindow_memLp hf s t).toLp _)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun k => (r k).grid.field_memLp (r k).data)
      _ (timeWindow_memLp hf s t)).mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => bot_le)
    intro k
    dsimp only
    rw [eqk, eqH, Pi.sub_def, ← Set.indicator_sub]
    exact eLpNorm_indicator_le _ hm.nullMeasurableSet
  have hc := (closureIntegral W).continuous.continuousAt.tendsto.comp
    (tendsto_subtype_rng.mpr hclip :
      Tendsto (fun k => Submodule.inclusion (elementarySubspace P F).le_topologicalClosure (r k).element)
        atTop (𝓝 ⟨_, (h.timeWindow s t).mem_closure (timeWindow_memLp hf s t)⟩))
  simpa only [Function.comp_def, closureIntegral_grid, predictableIntegral] using hc

theorem integralUpTo_aestronglyMeasurable (t : ℝ≥0) :
    AEStronglyMeasurable[F t] (integralUpTo W h hf t) P := by
  obtain ⟨r,hr,hl⟩ := exists_window_grid_limit W h hf 0 t bot_le
  apply (isClosed_aestronglyMeasurable (F.le t)).mem_of_tendsto hl
  apply Eventually.of_forall
  intro k
  exact ((ElementaryGrid.measurable_integral_of_right_le _ (r k).data W
    (fun i => (hr k i).2)).stronglyMeasurable.aestronglyMeasurable).congr
      ((r k).grid.memLp_integral (r k).data W).coeFn_toLp.symm

theorem integralUpTo_setIntegral_sub {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[F s] A) :
    ∫ ω in A, (integralUpTo W h hf t - integralUpTo W h hf s) ω ∂P = 0 := by
  rw [integralUpTo_sub W h hf hst]
  obtain ⟨r,hr,hl⟩ := exists_window_grid_limit W h hf s t hst
  let f : Lp ℝ 2 P → ℝ := fun X => ∫ ω in A, X ω ∂P
  have hc : Continuous f := by
    have he : f = fun X => inner ℝ (indicatorConstLp 2 (F.le s _ hA) (measure_ne_top P A) (1 : ℝ)) X :=
      funext fun X => (L2.inner_indicatorConstLp_one _ _ X).symm
    rw [he]
    exact continuous_const.inner continuous_id
  apply (isClosed_singleton.preimage hc).mem_of_tendsto hl
  apply Eventually.of_forall
  intro k
  change (∫ ω in A, (r k).value W ω ∂P) = 0
  rw [← (r k).grid.setIntegral_eq_zero_of_le_left (r k).data W (fun i => (hr k i).1) hA]
  exact integral_congr_ae (ae_restrict_of_ae ((r k).grid.memLp_integral (r k).data W).coeFn_toLp)

/-- A representative chosen separately at each time using its filtration sigma-algebra. -/
def integralProcess (t : ℝ≥0) : Ω → ℝ :=
  (integralUpTo_aestronglyMeasurable W h hf t).mk _

theorem integralProcess_ae (t : ℝ≥0) :
    (integralUpTo W h hf t : Ω → ℝ) =ᵐ[P] integralProcess W h hf t :=
  (integralUpTo_aestronglyMeasurable W h hf t).ae_eq_mk

theorem integralProcess_martingale : Martingale (integralProcess W h hf) F P := by
  have had (t) : StronglyMeasurable[F t] (integralProcess W h hf t) :=
    (integralUpTo_aestronglyMeasurable W h hf t).stronglyMeasurable_mk
  have hi (t) := ((Lp.memLp (integralUpTo W h hf t)).integrable (by norm_num)).congr
    (integralProcess_ae W h hf t)
  refine ⟨had, fun s t hst => ae_eq_of_ae_eq_trim (hm := F.le s) ?_⟩
  apply (integrable_condExp.trim (F.le s) stronglyMeasurable_condExp).ae_eq_of_forall_setIntegral_eq
    _ _ ((hi s).trim (F.le s) (had s))
  intro A hA _
  rw [← setIntegral_trim (F.le s) stronglyMeasurable_condExp hA,
    ← setIntegral_trim (F.le s) (had s) hA, setIntegral_condExp (F.le s) (hi t) hA]
  apply sub_eq_zero.mp
  rw [← integral_sub (hi t).integrableOn (hi s).integrableOn,
    ← integralUpTo_setIntegral_sub W h hf hst hA]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  exact ((integralProcess_ae W h hf t).symm.sub (integralProcess_ae W h hf s).symm).trans
    (Lp.coeFn_sub _ _).symm

end SheTheorem
