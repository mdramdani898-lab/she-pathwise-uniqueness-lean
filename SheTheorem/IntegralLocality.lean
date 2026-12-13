module

/- Adapted from the event restriction and stopping arguments of
SBM/WalshMartingale.lean and SBM/WalshStoppedProcess.lean in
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
public import SheTheorem.GridMartingale

@[expose] public section
open MeasureTheory Filter Set Topology
open scoped NNReal
noncomputable section
namespace SheTheorem

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ≥0 m} {s t : ℝ≥0} {A : Set Ω}
variable {H K : ℝ≥0 → Ω → ℝ → ℝ} (W : WhiteNoise P F)

private def restrictGrid (r : GridRep P F) (hs : ∀ i, s ≤ r.grid.left i)
    (hA : MeasurableSet[F s] A) : GridRep P F :=
  ⟨r.count, r.grid, fun i =>
    { count := (r.data i).count
      cell := (r.data i).cell
      coeff := fun j => A.indicator ((r.data i).coeff j)
      measurable := fun j => ((r.data i).measurable j).indicator (F.mono (hs i) _ hA)
      squareIntegrable := fun j => ((r.data i).squareIntegrable j).indicator
        (F.le s _ hA).nullMeasurableSet }⟩

private theorem restrictGrid_eq (r : GridRep P F) (hs : ∀ i, s ≤ r.grid.left i)
    (hA : MeasurableSet[F s] A) :
    (restrictGrid r hs hA).field = restrictL2
      (B := {p : ℝ × Ω × ℝ | p.2.1 ∈ A}) (measurable_snd.fst (F.le s _ hA)) r.field ∧
    (restrictGrid r hs hA).value W = restrictL2 (F.le s _ hA) (r.value W) := by
  let R := restrictGrid r hs hA
  constructor
  · apply Lp.ext
    refine (R.grid.field_memLp R.data).coeFn_toLp.trans
      (EventuallyEq.trans ?_ (restrictL2_ae _ r.field).symm)
    filter_upwards [(r.grid.field_memLp r.data).coeFn_toLp] with z hz
    change R.grid.productField R.data z = {p : ℝ × Ω × ℝ | p.2.1 ∈ A}.indicator
      ((r.grid.field_memLp r.data).toLp _) z
    by_cases ha : z.2.1 ∈ A
    · rw [indicator_of_mem (show z ∈ {p : ℝ × Ω × ℝ | p.2.1 ∈ A} from ha),hz]
      simp [R,restrictGrid,ElementaryGrid.productField,ElementaryGrid.field,ElementarySlab.spatial,ha]
      rfl
    · simp [R,restrictGrid,ElementaryGrid.productField,ElementaryGrid.field,ElementarySlab.spatial,
        Set.indicator,ha]
      apply Finset.sum_eq_zero
      intro i _
      split_ifs
      · apply Finset.sum_eq_zero
        intro j _
        exact ite_self _
      · rfl
  · apply Lp.ext
    refine (R.grid.memLp_integral R.data W).coeFn_toLp.trans
      (EventuallyEq.trans ?_ (restrictL2_ae _ (r.value W)).symm)
    filter_upwards [(r.grid.memLp_integral r.data W).coeFn_toLp] with ω hω
    change R.grid.integral R.data W ω = A.indicator ((r.grid.memLp_integral r.data W).toLp _) ω
    by_cases ha : ω ∈ A <;>
      simp [R,restrictGrid,ElementaryGrid.integral,ElementarySlab.integral,blockIntegral,ha,hω]
    rfl

variable (h : PredictableField F H)
variable (hf : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume)))

/-- Multiplication by a past event commutes with integration over a future window.
The witness is the actual restricted field in the closed domain of the isometry. -/
theorem integralUpTo_event (hst : s ≤ t) (hA : MeasurableSet[F s] A) :
    ∃ x : (elementarySubspace P F).topologicalClosure,
      (x.val : ℝ × Ω × ℝ → ℝ) =ᵐ[volume.prod (P.prod volume)]
        {p | p.2.1 ∈ A}.indicator (zeroExtendField (timeWindow s t H)) ∧
      (closureIntegral W x : Ω → ℝ) =ᵐ[P] A.indicator
        (fun ω => integralUpTo W h hf t ω - integralUpTo W h hf s ω) := by
  let inc := Submodule.inclusion (elementarySubspace P F).le_topologicalClosure
  let y : (elementarySubspace P F).topologicalClosure :=
    ⟨_,(h.timeWindow s t).mem_closure (timeWindow_memLp hf s t)⟩
  let B := {p : ℝ × Ω × ℝ | p.2.1 ∈ A}
  have hB : MeasurableSet B := measurable_snd.fst (F.le s _ hA)
  obtain ⟨r,hr,hl⟩ := exists_window_grid_limit W h hf s t hst
  have ht : Tendsto (fun n => inc (r n).element) atTop (𝓝 y) := by
    apply (closureIntegral W).isometry.isEmbedding.tendsto_nhds_iff.mpr
    simp only [Function.comp_def,inc,closureIntegral_grid]
    exact hl
  have ht' : Tendsto (fun n => (r n).field) atTop (𝓝 y.val) := tendsto_subtype_rng.mp ht
  let R (n : ℕ) := restrictGrid (r n) (fun i => (hr n i).1) hA
  have he (n : ℕ) := restrictGrid_eq W (r n) (fun i => (hr n i).1) hA
  have hrx : Tendsto (fun n => (R n).field) atTop (𝓝 (restrictL2 hB y.val)) :=
    ((continuous_restrictL2 hB).continuousAt.tendsto.comp ht').congr fun n => (he n).1.symm
  let x : (elementarySubspace P F).topologicalClosure :=
    ⟨_, (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hrx
      (.of_forall fun n => (inc (R n).element).property)⟩
  have hcx : Tendsto (fun n => inc (R n).element) atTop (𝓝 x) := tendsto_subtype_rng.mpr hrx
  have hx : closureIntegral W x = restrictL2 (F.le s _ hA) (closureIntegral W y) := by
    apply tendsto_nhds_unique ((closureIntegral W).continuous.continuousAt.tendsto.comp hcx)
    apply ((continuous_restrictL2 (F.le s _ hA)).continuousAt.tendsto.comp hl).congr
    intro n
    exact (he n).2.symm.trans (closureIntegral_grid W (R n)).symm
  refine ⟨x,(restrictL2_ae hB y.val).trans (timeWindow_memLp hf s t).coeFn_toLp.indicator,?_⟩
  rw [hx]
  have hd : closureIntegral W y = integralUpTo W h hf t - integralUpTo W h hf s :=
    (integralUpTo_sub W h hf hst).symm
  rw [hd]
  exact (restrictL2_ae _ _).trans (Lp.coeFn_sub _ _).indicator

theorem integralUpTo_sub_congr_event (k : PredictableField F K)
    (kf : MemLp (zeroExtendField K) 2 (volume.prod (P.prod volume)))
    (hst : s ≤ t) (hA : MeasurableSet[F s] A)
    (he : ∀ ω ∈ A, ∀ q ∈ Ioc s t, ∀ x, H q ω x = K q ω x) :
    ∀ᵐ ω ∂P, ω ∈ A → integralUpTo W h hf t ω - integralUpTo W h hf s ω =
      integralUpTo W k kf t ω - integralUpTo W k kf s ω := by
  obtain ⟨x,hx,hx'⟩ := integralUpTo_event W h hf hst hA
  obtain ⟨y,hy,hy'⟩ := integralUpTo_event W k kf hst hA
  have hxy : x = y := by
    apply Subtype.ext
    apply Lp.ext
    refine hx.trans (EventuallyEq.trans ?_ hy.symm)
    filter_upwards [] with p
    simp only [Set.indicator,mem_ofPred_eq,zeroExtendField,timeWindow]
    split_ifs with ha _ hq
    · exact he _ ha _ hq _
    all_goals rfl
  subst y
  filter_upwards [hx',hy'] with ω h₁ h₂ ha
  simpa only [indicator_of_mem ha] using h₁.symm.trans h₂

theorem integralUpTo_sub_zero_event (hst : s ≤ t) (hA : MeasurableSet[F s] A)
    (he : ∀ ω ∈ A, ∀ q ∈ Ioc s t, ∀ x, H q ω x = 0) :
    ∀ᵐ ω ∂P, ω ∈ A → integralUpTo W h hf t ω = integralUpTo W h hf s ω := by
  obtain ⟨x,hx,hx'⟩ := integralUpTo_event W h hf hst hA
  have hzero : x = 0 := by
    apply Subtype.ext
    apply Lp.ext
    refine hx.trans (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
    filter_upwards [] with p
    simp only [Set.indicator,mem_ofPred_eq,zeroExtendField,timeWindow,Pi.zero_apply]
    split_ifs with ha _ hq
    · exact he _ ha _ hq _
    all_goals rfl
  rw [hzero,map_zero] at hx'
  filter_upwards [hx',Lp.coeFn_zero ℝ 2 P] with ω h₁ h₂ ha
  apply sub_eq_zero.mp
  simpa only [indicator_of_mem ha,Pi.zero_apply] using h₁.symm.trans h₂

end SheTheorem
