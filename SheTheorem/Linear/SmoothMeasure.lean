module
public import SheTheorem.Linear.SmoothWalsh
public import SheTheorem.ContinuousIntegral

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear.Smooth
open WeightedConvolution

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} (W : WhiteNoise P F) (ε : ℝ≥0)
  {s t T : ℝ≥0} {A : Set Ω} (D : SpatialCell)

def block (s t : ℝ≥0) (A : Set Ω) (D : SpatialCell) : SolutionField Ω :=
  D.field s t (A.indicator (fun _ => 1))

theorem block_pred (t : ℝ≥0) (hA : MeasurableSet[F s] A) (D : SpatialCell) :
    PredictableField F (block s t A D) :=
  D.predictable_field _ _ (measurable_const.indicator hA)

omit m in
theorem block_eq (s t : ℝ≥0) (A : Set Ω) (D : SpatialCell) :
    zeroExtendField (block s t A D) = (predictableBlock s t A D).indicator (fun _ => 1) := by
  funext z
  by_cases h : 0 ≤ z.1
  · have e : z.1.toNNReal ∈ Ioc s t ↔ z.1 ∈ Ioc (s:ℝ) (t:ℝ) := by
      simp only [mem_Ioc,← NNReal.coe_lt_coe,← NNReal.coe_le_coe,Real.coe_toNNReal _ h]
    by_cases ht : z.1 ∈ Ioc (s:ℝ) (t:ℝ) <;> by_cases ha : z.2.1 ∈ A <;>
      by_cases hd : z.2.2 ∈ D.carrier <;>
      simp [zeroExtendField,h,block,SpatialCell.field,e,predictableBlock,ht,ha,hd]
  have he : ¬ (s:ℝ) < z.1 := fun he => h (s.property.trans he.le)
  simp [zeroExtendField,h,predictableBlock,indicator,he]

theorem block_mem (hst : s ≤ t) (hA : MeasurableSet[F s] A) (D : SpatialCell) :
    MemLp (zeroExtendField (block s t A D)) 2 (noiseMeasure P) := by
  rw [block_eq]
  exact predictableBlock_memLp hst hA D

/-- M^ε_t(D) as a fixed-time L²(P) class on the original white-noise space. -/
def M (t : ℝ≥0) : Lp ℝ 2 P :=
  value W ε (block_pred t (F := F) (s := 0) MeasurableSet.univ D)
    (block_mem bot_le (F := F) MeasurableSet.univ D)

theorem M_window (ht : t ≤ T) :
    integralUpTo W (pred ε (block_pred T (F := F) (s := 0) MeasurableSet.univ D))
      (mem ε (block_pred T (F := F) (s := 0) MeasurableSet.univ D) (block_mem (P := P) (F := F) (s := 0) (t := T) bot_le MeasurableSet.univ D)) t =
      M W ε D t := by
  unfold M value integralUpTo predictableIntegral
  apply congrArg (closureIntegral W)
  apply Subtype.ext
  let f (q : ℝ≥0) := mem ε (block_pred q (F := F) (s := 0) MeasurableSet.univ D)
    (block_mem (P := P) (F := F) (s := 0) (t := q) bot_le MeasurableSet.univ D)
  apply MemLp.toLp_congr (timeWindow_memLp (f T) 0 t) (f t)
  rw [window]
  have he : timeWindow 0 t (block 0 T (univ : Set Ω) D) = block 0 t univ D := by
    funext q ω x
    by_cases h : q ∈ Ioc 0 t
    · have h' : q ∈ Ioc 0 T := ⟨h.1,h.2.trans ht⟩
      simp [timeWindow,h,h',block,SpatialCell.field]
    simp [timeWindow,h,block,SpatialCell.field]
  rw [he]

theorem continuous_M [F.IsComplete P] (T : ℝ≥0) :
    ∃ Y : ℝ≥0 → Ω → ℝ, Martingale Y F P ∧ (∀ t ≤ T, Y t =ᵐ[P] (M W ε D t : Ω → ℝ)) ∧
      ∀ ω, Continuous (fun t => Y t ω) := by
  let h := block_pred T (F := F) (s := 0) MeasurableSet.univ D
  let hf := block_mem (P := P) (F := F) (s := 0) (t := T) bot_le MeasurableSet.univ D
  obtain ⟨Y,hm,hy,hc⟩ := exists_continuous_integral_martingale W (pred ε h) (mem ε h hf)
  refine ⟨Y,hm,fun q hq => ?_,hc⟩
  rw [← M_window W ε D hq]
  exact (hy q).trans (integralProcess_ae W _ _ q).symm

theorem M_white (t : ℝ≥0) :
    (M W 0 D t : Ω → ℝ) =ᵐ[P] W.value (D.rectangle 0 t) := by
  let R := blockRep (P := P) (F := F) (s := 0) (t := t) bot_le MeasurableSet.univ D
  rw [M,value_zero,predictableIntegral_grid _ _ _ R (by
    unfold R
    rw [blockRep_field,block_eq])]
  apply ((R.grid.memLp_integral R.data W).coeFn_toLp).trans
  filter_upwards [] with ω
  change (∑ _ : Fin 1, ∑ _ : Fin 1, blockIntegral W D 0 t
    (univ.indicator (fun _ => 1)) ω) = _
  simp [blockIntegral]

/-- The generator identity behind (28), for every past event. -/
theorem block_value (hst : s ≤ t) (hA : MeasurableSet[F s] A) :
    value W ε (block_pred t hA D) (block_mem hst hA D) =
      restrictL2 (F.le s _ hA) (M W ε D t - M W ε D s) := by
  let h := block_pred t (F := F) (s := 0) MeasurableSet.univ D
  let hf := block_mem (P := P) (F := F) (s := 0) (t := t) bot_le MeasurableSet.univ D
  obtain ⟨x,hx,he⟩ := integralUpTo_event W (pred ε h) (mem ε h hf) hst hA
  have hi : value W ε (block_pred t hA D) (block_mem hst hA D) = closureIntegral W x := by
    apply congrArg (closureIntegral W)
    apply Subtype.ext
    apply Lp.ext
    refine (mem ε (block_pred t hA D) (block_mem hst hA D (P := P))).coeFn_toLp.trans
      (EventuallyEq.trans ?_ hx.symm)
    filter_upwards [] with z
    by_cases ha : z.2.1 ∈ A
    · by_cases hq : z.1.toNNReal ∈ Ioc s t
      · have hu : z.1.toNNReal ∈ Ioc 0 t := ⟨bot_le.trans_lt hq.1,hq.2⟩
        simp [zeroExtendField,timeWindow,field,heatAverage,block,SpatialCell.field,ha,hq,hu]
      simp [zeroExtendField,timeWindow,field,heatAverage,block,SpatialCell.field,ha,hq]
    simp [zeroExtendField,field,heatAverage,block,SpatialCell.field,ha]
  rw [hi,← M_window W ε D (le_refl t),← M_window W ε D hst]
  apply Lp.ext
  exact he.trans ((restrictL2_ae _ _).trans (Lp.coeFn_sub _ _).indicator).symm

end SheTheorem.Linear.Smooth
