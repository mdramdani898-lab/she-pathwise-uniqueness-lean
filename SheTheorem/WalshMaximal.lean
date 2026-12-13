module
/-
Adapted from SBM/WalshMaximal.lean and SBM/WalshApproximation.lean in
https://github.com/zhenyao-sun/SBM-Nonuniqueness-Lean/tree/6ba7a902bfa220028bbb2840abdd04bd0e100e81

MIT License

Copyright (c) 2026 Zhenyao_Sun

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import SheTheorem.GlobalNoisePath

@[expose] public section
open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace SheTheorem

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
variable {F : Filtration ℝ≥0 m}

/-- Doob's maximal inequality on a finite set of deterministic times below
a common terminal time. -/
theorem doob_finiteGrid {X : ℝ≥0 → Ω → ℝ} (hX : Submartingale X F P)
    (hNN : 0 ≤ X) (S : Finset ℝ≥0) (T : ℝ≥0) (hS : ∀ t ∈ S, t ≤ T) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * P {ω | ∃ t ∈ S, (ε : ℝ) ≤ X t ω} ≤
      ENNReal.ofReal (∫ ω, X T ω ∂P) := by
  let rank := S.orderEmbOfFin (k := S.card) rfl
  let τ (n : ℕ) : ℝ≥0 := if h : n < S.card then rank ⟨n, h⟩ else T
  have hmono : Monotone τ := by
    intro i j hij
    by_cases hj : j < S.card
    · have hi := hij.trans_lt hj
      simp only [τ, dite_eq_left hi, dite_eq_left hj]
      exact rank.monotone hij
    · rw [show τ j = T from dite_eq_right hj]
      by_cases hi : i < S.card
      · simp only [τ, dite_eq_left hi]
        exact hS _ (S.orderEmbOfFin_mem rfl ⟨i, hi⟩)
      · simp [τ, hi]
  let G : Filtration ℕ m :=
    { seq := fun n => F (τ n)
      mono' := fun _ _ hij => F.mono (hmono hij)
      le' := fun n => F.le (τ n) }
  let Y : ℕ → Ω → ℝ := X ∘ τ
  have hY : Submartingale Y G P :=
    ⟨fun n => hX.1 (τ n), fun i j h => hX.2.1 (τ i) (τ j) (hmono h),
      fun n => hX.integrable (τ n)⟩
  let B := {ω | (ε : ℝ) ≤ (Finset.range (S.card + 1)).sup'
    Finset.nonempty_range_add_one fun k => Y k ω}
  have hB : {ω | ∃ t ∈ S, (ε : ℝ) ≤ X t ω} ⊆ B := by
    rintro ω ⟨t, ht, hε⟩
    have ht' : t ∈ range rank := by rwa [S.range_orderEmbOfFin]
    obtain ⟨i, rfl⟩ := ht'
    have hi : i.val ∈ Finset.range (S.card + 1) :=
      Finset.mem_range.mpr (i.isLt.trans (Nat.lt_succ_self _))
    have hτ : τ i.val = rank i := dite_eq_left i.isLt
    change (ε : ℝ) ≤ (Finset.range (S.card + 1)).sup'
      Finset.nonempty_range_add_one (fun k => Y k ω)
    refine hε.trans ?_
    rw [← hτ]
    exact Finset.le_sup' (fun k => Y k ω) hi
  have hEnd : Y S.card = X T := by simp [Y, τ]
  have hNonneg : 0 ≤ Y := fun n => hNN (τ n)
  calc
    _ ≤ (ε : ℝ≥0∞) * P B := mul_le_mul_right (measure_mono hB) _
    _ ≤ ENNReal.ofReal (∫ ω in B, Y S.card ω ∂P) := by
      simpa only [ENNReal.smul_def] using maximal_ineq hY hNonneg (ε := ε) S.card
    _ ≤ _ := by
      rw [hEnd]
      exact ENNReal.ofReal_le_ofReal (setIntegral_le_integral (hX.integrable T)
        (ae_of_all _ (hNN T)))

/-- Doob's maximal bound on an enumerated countable set of times. -/
theorem doob_countableGrid {X : ℝ≥0 → Ω → ℝ} (hX : Submartingale X F P)
    (hNN : 0 ≤ X) (q : ℕ → ℝ≥0) (T : ℝ≥0) (hq : ∀ i, q i ≤ T) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * P {ω | ∃ n, (ε : ℝ) ≤ X (q n) ω} ≤
      ENNReal.ofReal (∫ ω, X T ω ∂P) := by
  classical
  let S (n : ℕ) := (Finset.range n).image q
  let E (n : ℕ) := {ω | ∃ t ∈ S n, (ε : ℝ) ≤ X t ω}
  have hmono : Monotone E := by
    intro i j hij ω hω
    obtain ⟨t, ht, hε⟩ := hω
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨q k, Finset.mem_image.mpr
      ⟨k, Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hij), rfl⟩, hε⟩
  have hUnion : (⋃ n, E n) = {ω | ∃ n, (ε : ℝ) ≤ X (q n) ω} := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨n, t, ht, hε⟩
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨k, hε⟩
    · rintro ⟨k, hε⟩
      exact ⟨k + 1, q k, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩, hε⟩
  rw [← hUnion, hmono.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun n => doob_finiteGrid hX hNN (S n) T ?_ ε
  intro t ht
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
  exact hq k

omit [IsFiniteMeasure P] in
private theorem abs_condExp_le (f : Ω → ℝ) (hf : Integrable f P)
    (G : MeasurableSpace Ω) :
    (fun ω => |P[f | G] ω|) ≤ᵐ[P] P[(fun ω => |f ω|) | G] := by
  have hpos := condExp_mono hf hf.abs (ae_of_all _ (fun ω => le_abs_self (f ω))) (m := G)
  have hneg := condExp_mono hf.neg hf.abs (ae_of_all _ (fun ω => neg_le_abs (f ω))) (m := G)
  filter_upwards [hpos, hneg, condExp_neg f G] with ω h₁ h₂ h₃
  change P[f | G] ω ≤ P[(fun ω => |f ω|) | G] ω at h₁
  change P[-f | G] ω ≤ P[(fun ω => |f ω|) | G] ω at h₂
  rw [h₃] at h₂
  change -P[f | G] ω ≤ _ at h₂
  exact abs_le.mpr ⟨by linarith, h₁⟩

omit [IsFiniteMeasure P] in
/-- Taking absolute values makes a real martingale a nonnegative submartingale. -/
theorem abs_submartingale_of_martingale {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X F P) :
    Submartingale (fun t ω => |X t ω|) F P := by
  refine ⟨fun t => by simpa only [Real.norm_eq_abs] using (hX.1 t).norm,
    ?_, fun t => (hX.integrable t).abs⟩
  intro s t hst
  filter_upwards [hX.2 s t hst, abs_condExp_le (X t) (hX.integrable t) (F s)]
    with ω hω h
  rwa [hω] at h

/-- On a countable grid, the conditional-expectation martingale is
controlled by the first absolute moment of its terminal variable. -/
theorem doob_condExp_countableGrid [SigmaFiniteFiltration P F]
    (u : Ω → ℝ) (hu : Integrable u P) (q : ℕ → ℝ≥0) (T : ℝ≥0)
    (hq : ∀ i, q i ≤ T) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * P {ω | ∃ n, (ε : ℝ) ≤ |P[u | F (q n)] ω|} ≤
      ENNReal.ofReal (∫ ω, |u ω| ∂P) := by
  have hMart := martingale_condExp u F P
  have hBound := doob_countableGrid (abs_submartingale_of_martingale hMart)
    (fun _ ω => abs_nonneg _) q T hq ε
  refine hBound.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← integral_condExp (m := F T) (f := fun ω => |u ω|) (F.le T)]
  exact integral_mono_ae integrable_condExp.abs integrable_condExp (abs_condExp_le u hu (F T))

noncomputable def sequenceLimit (Y : ℕ → ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  Y 0 t + ∑' n, (Y (n + 1) t - Y n t)

theorem continuous_tendsto_of_geometric_increments (Y : ℕ → ℝ≥0 → ℝ)
    (hY : ∀ n, Continuous (Y n))
    (hsmall : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ t ≤ (k : ℝ≥0),
      |Y (n + 1) t - Y n t| ≤ (1 / 2 : ℝ) ^ n) :
    Continuous (sequenceLimit Y) ∧
      ∀ t, Tendsto (fun n => Y n t) atTop (𝓝 (sequenceLimit Y t)) := by
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hU (k : ℕ) : TendstoUniformlyOn
      (fun N t => ∑ n ∈ Finset.range N, (Y (n + 1) t - Y n t))
      (fun t => ∑' n, (Y (n + 1) t - Y n t)) atTop (Iic (k : ℝ≥0)) :=
    tendstoUniformlyOn_tsum_nat_eventually hgeom (by simpa [Real.norm_eq_abs] using hsmall k)
  constructor
  · apply continuous_iff_continuousAt.2
    intro t
    obtain ⟨k, hk⟩ := exists_nat_gt t
    have hc := (hU k).continuousOn (Eventually.of_forall fun n =>
      continuousOn_finsetSum _ fun j _ => ((hY (j + 1)).sub (hY j)).continuousOn).frequently
    exact ((hY 0).continuousOn.add hc).continuousAt (Iic_mem_nhds hk)
  · intro t
    obtain ⟨k, hk⟩ := exists_nat_gt t
    have ht := (hU k).tendsto_at (show t ∈ Iic (k : ℝ≥0) from hk.le)
    change Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (Y (n + 1) t - Y n t))
      atTop _ at ht
    simp_rw [Finset.sum_range_sub (fun n => Y n t)] at ht
    have h0 : Tendsto (fun _ : ℕ => Y 0 t) atTop (𝓝 (Y 0 t)) := tendsto_const_nhds
    simpa [sequenceLimit] using h0.add ht


section Approximation
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ≥0 m}

private noncomputable def gridClock (n : ℕ) (i : ℕ) : Iic (n : ℝ≥0) :=
  TopologicalSpace.denseSeq _ i

def continuousCondExp (P : Measure Ω) (F : Filtration ℝ≥0 m) : Set (Lp ℝ 2 P) :=
  {u | ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Y t =ᵐ[P] P[(u : Ω → ℝ) | F t]) ∧
    ∀ ω, Continuous (fun t => Y t ω)}

private theorem ofReal_integral_abs_le_Lp (u : Lp ℝ 2 P) :
    ENNReal.ofReal (∫ ω, |u ω| ∂P) ≤ ENNReal.ofReal ‖u‖ := by
  simp only [← Real.norm_eq_abs]
  rw [ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp u).integrable (by norm_num)),
    ← eLpNorm_one_eq_lintegral_eNorm, ofReal_norm, Lp.eNorm_def]
  · exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  · exact (Lp.memLp u).aestronglyMeasurable

private theorem geometric_increment_bounds_ae
    (U : ℕ → Lp ℝ 2 P) (Y : ℕ → ℝ≥0 → Ω → ℝ)
    (hY : ∀ n t, Y n t =ᵐ[P] P[(U n : Ω → ℝ) | F t])
    (hC : ∀ n ω, Continuous (fun t => Y n t ω))
    (hU : ∀ n, ‖U (n + 1) - U n‖ ≤ (1 / 4 : ℝ) ^ n) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ n in atTop, ∀ t ≤ (k : ℝ≥0),
      |Y (n + 1) t ω - Y n t ω| ≤ (1 / 2 : ℝ) ^ n := by
  let ε (n : ℕ) : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ n
  let E (n : ℕ) := {ω | ∃ i : ℕ, (ε n : ℝ) ≤
     |Y (n + 1) (gridClock n i) ω - Y n (gridClock n i) ω|}
  have hμ (n : ℕ) : P (E n) ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
    let d := U (n + 1) - U n
    have hdiff (t : ℝ≥0) :
        (fun ω => Y (n + 1) t ω - Y n t ω) =ᵐ[P] P[(d : Ω → ℝ) | F t] := by
      have h := (condExp_congr_ae (Lp.coeFn_sub (U (n + 1)) (U n))).trans
        (condExp_sub ((Lp.memLp (U (n + 1))).integrable (by norm_num))
          ((Lp.memLp (U n)).integrable (by norm_num)) (F t))
      refine (show (fun ω => Y (n + 1) t ω - Y n t ω) =ᵐ[P]
        (P[(U (n + 1) : Ω → ℝ) | F t] - P[(U n : Ω → ℝ) | F t])
        from (hY (n + 1) t).sub (hY n t)).trans h.symm
    have hall : ∀ᵐ ω ∂P, ∀ i : ℕ, Y (n + 1) (gridClock n i) ω - Y n (gridClock n i) ω
        = P[(d : Ω → ℝ) | F (gridClock n i)] ω :=
      ae_all_iff.mpr (fun i => hdiff (gridClock n i))
    have hset : E n =ᵐ[P] {ω | ∃ i : ℕ, (ε n : ℝ) ≤
        |P[(d : Ω → ℝ) | F (gridClock n i)] ω|} := by
      filter_upwards [hall] with ω hω
      change (∃ i : ℕ, (ε n : ℝ) ≤ |Y (n + 1) (gridClock n i) ω - Y n (gridClock n i) ω|) ↔
        (∃ i : ℕ, (ε n : ℝ) ≤ |P[(d : Ω → ℝ) | F (gridClock n i)] ω|)
      simp_rw [hω]
    have hDoob := doob_condExp_countableGrid (F := F) (d : Ω → ℝ)
      ((Lp.memLp d).integrable (by norm_num)) (fun i => (gridClock n i).val) n
      (fun i => (gridClock n i).property) (ε n)
    have hfirst := (ofReal_integral_abs_le_Lp d).trans (ENNReal.ofReal_le_ofReal (hU n))
    rw [← measure_congr hset] at hDoob
    have hε (n : ℕ) : (ε n : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) ^ n := by simp [ε, ENNReal.inv_pow]
    have hSquare : ENNReal.ofReal ((1 / 4 : ℝ) ^ n) = (ε n : ℝ≥0∞) *
        (2⁻¹ : ℝ≥0∞) ^ n := by
      rw [ENNReal.ofReal_pow (by norm_num), hε, ← mul_pow]
      have hconst : ENNReal.ofReal (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
          ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2) by norm_num,
        ENNReal.ofReal_mul (by norm_num), hconst]
    exact (ENNReal.mul_le_mul_iff_right (by simp [hε]) (by simp)).mp
      (hDoob.trans (hfirst.trans_eq hSquare))
  have hsum : (∑' n, P (E n)) ≠ ∞ := by
    apply ne_of_lt
    calc
      _ ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n := tsum_le_tsum hμ
      _ < ∞ := by simp
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  intro k
  filter_upwards [hω, eventually_ge_atTop k] with n hn hk
  intro t ht
  let t' : Iic (n : ℝ≥0) := ⟨t, ht.trans (by exact_mod_cast hk)⟩
  have hclosed : IsClosed {r : Iic (n : ℝ≥0) | |Y (n+1) r ω - Y n r ω| ≤ (ε n : ℝ)} :=
    isClosed_le (((hC (n+1) ω).sub (hC n ω)).abs.comp continuous_subtype_val) continuous_const
  have hall : |Y (n+1) t' ω - Y n t' ω| ≤ (ε n : ℝ) := (TopologicalSpace.denseRange_denseSeq (Iic (n : ℝ≥0))).induction_on t' hclosed
    (fun i => le_of_lt (lt_of_not_ge (fun h => hn ⟨i,h⟩)))
  simpa [ε, one_div, t'] using hall

/-- Continuous versions of the conditional-expectation martingales are
preserved by limits of terminal variables in (L^2). -/
theorem isClosed_continuousCondExp (F : Filtration ℝ≥0 m) :
    IsClosed (continuousCondExp P F : Set (Lp ℝ 2 P)) := by
  classical
  apply isClosed_of_closure_subset
  intro u hu
  have hnear (n : ℕ) : ∃ v ∈ continuousCondExp P F,
      dist u v < (1 / 4 : ℝ) ^ (n + 1) :=
    Metric.mem_closure_iff.mp hu _ (by positivity)
  choose U hU hclose using hnear
  have hdiff (n : ℕ) : ‖U (n + 1) - U n‖ ≤ (1 / 4 : ℝ) ^ n := by
    rw [← dist_eq_norm]
    calc
      _ ≤ dist (U (n + 1)) u + dist u (U n) := dist_triangle _ _ _
      _ ≤ (1 / 4 : ℝ) ^ (n + 1 + 1) + (1 / 4 : ℝ) ^ (n + 1) :=
        add_le_add (by simpa only [dist_comm] using (hclose (n + 1)).le) (hclose n).le
      _ ≤ _ := by
        simp only [pow_succ]
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) n]
  have hT : Tendsto U atTop (𝓝 u) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ => (1 / 4 : ℝ) ^ (n + 1))
      (fun _ => dist_nonneg) (fun n => ?_) ?_
    · have h := (hclose n).le
      rw [dist_comm] at h
      exact h
    · have h : Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      exact h.comp (tendsto_add_atTop_nat 1)
  choose Y hY hC using hU
  let good := {ω | ∀ k : ℕ, ∀ᶠ n in atTop, ∀ t ≤ (k : ℝ≥0),
    |Y (n + 1) t ω - Y n t ω| ≤ (1 / 2 : ℝ) ^ n}
  have hgood : ∀ᵐ ω ∂P, ω ∈ good :=
    geometric_increment_bounds_ae U Y hY hC hdiff
  let Z : ℝ≥0 → Ω → ℝ := fun t ω =>
    if ω ∈ good then sequenceLimit (fun n r => Y n r ω) t else 0
  have hZcont (ω : Ω) : Continuous (fun t => Z t ω) := by
    by_cases hω : ω ∈ good
    · simpa [Z, hω] using
        (continuous_tendsto_of_geometric_increments (fun n r => Y n r ω)
          (fun n => hC n ω) hω).1
    · simpa [Z, hω] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
  refine ⟨Z, ?_, hZcont⟩
  intro t
  have hYmeas (n : ℕ) : AEStronglyMeasurable (Y n t) P := by
    have hm : StronglyMeasurable[F t]
        (P[(U n : Ω → ℝ) | F t]) := stronglyMeasurable_condExp
    exact (hm.mono (F.le t)).aestronglyMeasurable.congr (hY n t).symm
  have hZmeasure : TendstoInMeasure P (fun n => Y n t) atTop (Z t) := by
    apply tendstoInMeasure_of_tendsto_ae hYmeas
    filter_upwards [hgood] with ω hω
    simpa [Z, hω] using (continuous_tendsto_of_geometric_increments
      (fun n r => Y n r ω) (fun n => hC n ω) hω).2 t
  let L : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
    (lpMeas ℝ ℝ (F t) 2 P).subtypeL.comp (condExpL2 ℝ ℝ (F.le t))
  have hL (v : Lp ℝ 2 P) :
      (L v : Ω → ℝ) =ᵐ[P] P[(v : Ω → ℝ) | F t] := by
    simpa only [L, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Lp.toLp_coeFn] using
      (Lp.memLp v).condExpL2_ae_eq_condExp (𝕜 := ℝ) (F.le t)
  have hLp : Tendsto (fun n => L (U n)) atTop (𝓝 (L u)) :=
    L.continuous.continuousAt.tendsto.comp hT
  have hUmeasure : TendstoInMeasure P (fun n => Y n t) atTop
      P[(u : Ω → ℝ) | F t] :=
    TendstoInMeasure.congr (fun n => (hL (U n)).trans (hY n t).symm)
      (hL u) (tendstoInMeasure_of_tendsto_Lp hLp)
  exact tendstoInMeasure_ae_unique hZmeasure hUmeasure

end Approximation
end SheTheorem
