module
public import SheTheorem.Linear.SmoothMeasure

@[expose] public section
open TopologicalSpace MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear.Smooth
open WeightedConvolution

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H G : SolutionField Ω} (W : WhiteNoise P F)
    (ε T : ℝ≥0) (D E : SpatialCell)

variable {T}
structure Version (X : ℝ≥0 → Ω → ℝ) : Prop where
  mart : Martingale X F P
  continuous : ∀ ω, Continuous (fun q => X q ω)
  version : ∀ t, X t =ᵐ[P] (M W ε D t : Ω → ℝ)

variable {W ε D}
omit [IsProbabilityMeasure P] in
theorem by_intervals [F.IsComplete P] {X : ℝ≥0 → Ω → ℝ}
    (h : ∀ T, ∃ Y, Martingale Y F P ∧ ∀ t ≤ T, X t =ᵐ[P] Y t) :
    Martingale X F P := by
  constructor
  · intro t
    obtain ⟨Y,hm,he⟩ := h t
    apply Measurable.stronglyMeasurable
    intro A hA
    apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) ((hm.1 t).measurable hA)
    filter_upwards [he t le_rfl] with ω hw
    exact show X t ω ∈ A ↔ _ from by rw [hw]; rfl
  intro s t hst
  obtain ⟨Y,hm,he⟩ := h t
  exact (condExp_congr_ae (he t le_rfl)).trans ((hm.2 s t hst).trans (he s hst).symm)

variable (W ε D)
/-- A single continuous martingale on all nonnegative times, built from the
same noise via countably many finite-window versions. -/
theorem global_M [F.IsComplete P] : ∃ X, Version W ε D X := by
  classical
  choose Y hm he hc using continuous_M W ε D
  let good (ω : Ω) := ∀ n k : ℕ, ∀ t : ℝ≥0, t ≤ n → t ≤ k → Y n t ω = Y k t ω
  have hg : ∀ᵐ ω ∂P, good ω := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro k
    let S := Iic (min (n:ℝ≥0) k)
    let : Nonempty S := ⟨⟨0,show (0:ℝ≥0) ≤ min (n:ℝ≥0) k from bot_le⟩⟩
    have eq (t : S) := (he n t (t.property.trans (min_le_left ..))).trans
      (he k t (t.property.trans (min_le_right ..))).symm
    filter_upwards [ae_all_iff.mpr (fun i : ℕ => eq (denseSeq S i))] with ω hw
    have hall := (denseRange_denseSeq S).equalizer
      ((hc n ω).comp continuous_subtype_val) ((hc k ω).comp continuous_subtype_val) (funext hw)
    intro t hn hk
    exact congrFun hall (⟨t,le_min hn hk⟩ : S)
  let X (t : ℝ≥0) (ω : Ω) := if good ω then Y (⌈t⌉₊ : ℕ) t ω else 0
  have hx (t : ℝ≥0) : X t =ᵐ[P] (M W ε D t : Ω → ℝ) := by
    filter_upwards [hg,he _ t (Nat.le_ceil t)] with ω hw hz
    exact (ite_eq_left hw).trans hz
  refine ⟨X,by_intervals (fun T => ⟨Y T,hm T,fun t ht => (hx t).trans (he T t ht).symm⟩),?_,hx⟩
  intro ω
  by_cases hw : good ω
  · apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨n,hn⟩ := exists_nat_gt t
    apply ((hc n ω).continuousAt (x := t)).congr
    filter_upwards [gt_mem_nhds hn] with q hq
    simp only [X,ite_eq_left hw]
    exact hw n _ q hq.le (Nat.le_ceil q)
  simp only [X,ite_eq_right hw]
  exact continuous_const

end SheTheorem.Linear.Smooth
