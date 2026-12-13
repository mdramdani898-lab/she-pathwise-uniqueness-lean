module

public import SheTheorem.ContinuousIntegral
public import Mathlib.Probability.Process.LocalProperty

/- The countable future-event decomposition adapts SBM/PredictableStopping.lean
from https://github.com/zhenyao-sun/SBM-Nonuniqueness-Lean
at 6ba7a902bfa220028bbb2840abdd04bd0e100e81 to nonnegative time with infinity.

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

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 m}
variable {H : ℝ≥0 → Ω → ℝ → ℝ} {τ σ : Ω → WithTop ℝ≥0}

/-- The interval excludes time zero and includes the stopping time, even at a jump. -/
theorem predictable_stochasticInterval (hτ : IsStoppingTime F τ) :
    MeasurableSet[F.predictable] {p : ℝ≥0 × Ω | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ τ p.2} := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let q := denseSeq ℝ≥0
  have hd : Dense (range q) := denseRange_denseSeq _
  let B (i : ℕ) := Ioi (q i) ×ˢ {ω | τ ω ≤ (q i : WithTop ℝ≥0)}
  have hB (i) : MeasurableSet (B i) := measurableSet_predictable_Ioi_prod (hτ (q i))
  have he : {p : ℝ≥0 × Ω | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ τ p.2} =
      (Ioi (0 : ℝ≥0) ×ˢ (univ : Set Ω)) \ ⋃ i, B i := by
    ext ⟨t,ω⟩
    simp only [mem_ofPred_eq,Set.mem_sdiff,mem_prod,mem_univ,and_true,mem_Ioi,mem_iUnion,B]
    refine and_congr_right fun _ => ⟨fun ht ⟨i,hi,hi'⟩ =>
      (WithTop.coe_lt_coe.mpr hi).not_ge (ht.trans hi'), fun h => le_of_not_gt fun ht => ?_⟩
    obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp (ht.trans (WithTop.coe_lt_top t)).ne
    rw [← ha] at ht
    obtain ⟨_,⟨i,rfl⟩,hi,hj⟩ := hd.exists_between (WithTop.coe_lt_coe.mp ht)
    exact h ⟨i,hj,ha ▸ WithTop.coe_le_coe.mpr hi.le⟩
  rw [he]
  exact (measurableSet_predictable_Ioi_prod (𝓕 := F) (i := 0) MeasurableSet.univ).diff
    (MeasurableSet.iUnion hB)

def stopField (τ : Ω → WithTop ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) (x : ℝ) :=
  if 0 < t ∧ (t : WithTop ℝ≥0) ≤ τ ω then H t ω x else 0

theorem PredictableField.stopField (h : PredictableField F H) (hτ : IsStoppingTime F τ) :
    PredictableField F (stopField τ H) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact Measurable.ite (measurable_fst (β := ℝ) (predictable_stochasticInterval hτ)) h
    measurable_const

theorem stopField_stopField (hle : σ ≤ τ) :
    stopField σ (stopField τ H) = stopField σ H := by
  funext t ω x
  simp only [stopField]
  split_ifs with h h'
  · rfl
  · exact (h' ⟨h.1,h.2.trans (hle ω)⟩).elim
  · rfl

theorem stopField_const (t : ℝ≥0) :
    stopField (fun _ => (t : WithTop ℝ≥0)) H = timeWindow 0 t H := by
  funext q ω x
  simp only [stopField,timeWindow,mem_Ioc]
  split_ifs <;> simp_all only [WithTop.coe_le_coe]
  grind

theorem stopField_memLp (hτ : IsStoppingTime F τ)
    (hf : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume))) :
    MemLp (zeroExtendField (stopField τ H)) 2 (volume.prod (P.prod volume)) := by
  let B := {p : ℝ × Ω × ℝ | 0 < p.1.toNNReal ∧ (p.1.toNNReal : WithTop ℝ≥0) ≤ τ p.2.1}
  have hm : MeasurableSet B :=
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd.fst)
      (predictable_le_ambient F _ (predictable_stochasticInterval hτ))
  have he : zeroExtendField (stopField τ H) = B.indicator (zeroExtendField H) := by
    funext p
    simp only [zeroExtendField,stopField,B,indicator,mem_ofPred_eq]
    split_ifs <;> rfl
  rw [he]
  exact hf.indicator hm.nullMeasurableSet

/-- For deterministic stops this is the existing integral process as an L² class. -/
theorem predictableIntegral_stopField_const [IsProbabilityMeasure P] (W : WhiteNoise P F)
    (h : PredictableField F H)
    (hf : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume))) (t : ℝ≥0) :
    predictableIntegral W (h.stopField (isStoppingTime_const F t))
      (stopField_memLp (isStoppingTime_const F t) hf) = integralUpTo W h hf t := by
  unfold integralUpTo
  congr 1
  exact stopField_const t

end SheTheorem
