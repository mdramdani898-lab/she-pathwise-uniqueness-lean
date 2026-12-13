module
public import SheTheorem.Strong.Split

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
noncomputable section
namespace SheTheorem.JointLaw.Twins
open Picard

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F}

variable [F.IsComplete P] (W : WhiteNoise P F)
    (K : Kernel NoisePaths FieldPath) [IsMarkovKernel K] {g : NoisePaths → FieldPath}

/-- After concentration on a graph, the whole stopped path is measurable
in the completed raw past of the noise, for each deterministic time. -/
theorem prefix_selector (hs : Single (P.map (code W) ⊗ₘ K))
    (hd : ∀ᵐ z ∂P.map (code W), K z = Measure.dirac (g z)) (s : ℝ≥0) :
    Measurable[aug P (MeasurableSpace.comap (pastN s ∘ code W) inferInstance)]
      (prefixPath s ∘ g ∘ code W) := by
  have mc := noiseCoordinates_measurable W dictionary
  have : IsProbabilityMeasure (P.map (code W)) := ⟨by simp [Measure.map_apply mc]⟩
  have : IsProbabilityMeasure ((P.map (code W)).map (splitAtTime s)) :=
    ⟨by simp [Measure.map_apply (split_meas s)]⟩
  obtain ⟨_,L,_,hL⟩ := past_kernel_of_indepFun _ _ (prefix_meas s) (split_indep _ _ hs s)
  have he : ∀ᵐ z ∂P.map (code W), L (pastN s z) = Measure.dirac (prefixPath s (g z)) := by
    filter_upwards [ae_of_ae_map (split_meas s).aemeasurable hL,hd] with z hz hk
    change (K.comap merge merge_meas).map (prefixPath s) (splitAtTime s z) =
      L (pastN s z) at hz
    rw [Kernel.map_apply _ (prefix_meas s),Kernel.comap_apply,join_split,hk,
      Measure.map_dirac' (prefix_meas s)] at hz
    exact hz.symm
  intro A hA
  have hm : Measurable[MeasurableSpace.comap (pastN s ∘ code W) inferInstance]
      (fun ω => L (pastN s (code W ω)) A) :=
    (L.measurable_coe hA).comp (measurable_iff_comap_le.mpr le_rfl)
  refine ⟨_,hm (measurableSet_singleton 1),?_⟩
  filter_upwards [ae_of_ae_map mc.aemeasurable he] with ω hw
  change prefixPath s (g (code W ω)) ∈ A ↔ L (pastN s (code W ω)) A = 1
  rw [hw,dirac_eq_one_iff_mem hA]

theorem eval_meas (s : ℝ≥0) (x : ℝ) : Measurable (fun z : FieldPath => z s x) :=
  (CTem.continuous_joint_eval.comp
    ((continuous_eval_const s).prodMk (continuous_const (y := x)))).measurable

theorem selector_coord (hs : Single (P.map (code W) ⊗ₘ K))
    (hd : ∀ᵐ z ∂P.map (code W), K z = Measure.dirac (g z)) (s : ℝ≥0) (x : ℝ) :
    Measurable[aug P (MeasurableSpace.comap (pastN s ∘ code W) inferInstance)]
      (fun ω => g (code W ω) s x) := by
  simpa only [Function.comp_def,prefixPath,ContinuousMap.coe_mk,min_self] using
    (eval_meas s x).comp (prefix_selector W K hs hd s)

/-- The stronger raw-past statement supplies both predictability on the
given filtration and adaptation in the noise's own usual filtration. -/
theorem selector_predictable (hs : Single (P.map (code W) ⊗ₘ K))
    (hd : ∀ᵐ z ∂P.map (code W), K z = Measure.dirac (g z)) :
    PredictableField F (readPath (g ∘ code W)) ∧
      ∀ x : ℝ, Adapted W.naturalFiltration (fun t ω => g (code W ω) t x) := by
  have ha (s : ℝ≥0) (x : ℝ) := selector_coord W K hs hd s x
  constructor
  · apply Strip.predictable_of_continuous
    · exact fun ω => CTem.continuous_path_eval (g (code W ω)).continuous
    intro s x
    have hm := ha s x
    rw [← aug_raw W s] at hm
    refine hm.mono ?_ le_rfl
    rintro A ⟨B,hB,hAB⟩
    exact Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (W.rawFiltration_le s _ hB) hAB
  intro x s
  rw [natural_eq_code]
  apply measurable_iff_comap_le.mpr
  refine le_iInf₂ fun t hst => ?_
  have he := (eval_meas s x).comp (prefix_selector W K hs hd t)
  simp only [Function.comp_def,prefixPath,ContinuousMap.coe_mk,min_eq_left (le_of_lt hst)] at he
  exact he.comap_le

end SheTheorem.JointLaw.Twins
