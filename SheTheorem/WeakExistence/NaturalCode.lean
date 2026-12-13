module
public import SheTheorem.WeakExistence.ReconstructedNoise

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw
open Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)

open scoped symmDiff

omit [IsProbabilityMeasure P] in
theorem aug_join (P : Measure Ω) (a : MeasurableSpace Ω) :
    aug P a = a ⊔ MeasurableSpace.generateFrom {N : Set Ω | P N = 0} := by
  apply le_antisymm
  · rintro s ⟨t,ht,he⟩
    rw [← symmDiff_symmDiff_cancel_left t s]
    let b := MeasurableSpace.generateFrom {N : Set Ω | P N = 0}
    have hm : MeasurableSet[b] (t ∆ s) :=
      MeasurableSpace.measurableSet_generateFrom (measure_symmDiff_eq_zero_iff.mpr he.symm)
    exact ((show a ≤ a ⊔ b from le_sup_left) _ ht).symmDiff
      ((show b ≤ a ⊔ b from le_sup_right) _ hm)
  · apply sup_le (le_aug P _)
    exact MeasurableSpace.generateFrom_le fun s hs =>
      ⟨∅,@MeasurableSet.empty Ω a,ae_eq_empty.mpr hs⟩

omit [IsProbabilityMeasure P] in
theorem aug_extend (P : Measure Ω) {a b : MeasurableSpace Ω} (h : a ≤ aug P b) :
    aug P a ≤ aug P b := by
  rintro s ⟨t,ht,he⟩
  obtain ⟨u,hu,hu'⟩ := h t ht
  exact ⟨u,hu,he.trans hu'⟩

theorem coordinates_past_raw (s : ℝ≥0) :
    Measurable[aug P (W.rawFiltration s)] (pastN s ∘ code W) := by
  have h (i : ℕ) (t : ℝ≥0) :
      Measurable[aug P (W.rawFiltration s)] (fun ω => code W ω i (min t s)) := by
    refine aug_meas ?_ (globalNoise_ae W (dictionary i) (min t s))
    let A := (dictionary i).rectangle 0 (min t s)
    exact measurable_iff_comap_le.mpr
      (le_iSup (fun B : {B : NoiseSet // ∀ p ∈ B.carrier, p.1 ≤ (s:ℝ)} =>
        MeasurableSpace.comap (W.value B.val) inferInstance)
        ⟨A,fun _ hp => hp.1.2.trans (show ((min t s:ℝ≥0):ℝ) ≤ s from min_le_right ..)⟩)
  let : MeasurableSpace Ω := aug P (W.rawFiltration s)
  exact Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr (h i)

variable [F.IsComplete P]

omit [F.IsComplete P] in
theorem aug_raw (s : ℝ≥0) :
    aug P (W.rawFiltration s) = aug P (MeasurableSpace.comap (pastN s ∘ code W) inferInstance) := by
  refine le_antisymm (aug_extend P ?_) (aug_extend P (coordinates_past_raw W s).comap_le)
  apply iSup_le
  intro A
  obtain ⟨g,hg,he⟩ := (read_past W s A.val A.property).get
  have hm : Measurable[MeasurableSpace.comap (pastN s ∘ code W) inferInstance]
      (g ∘ (pastN s ∘ code W)) := hg.comp (measurable_iff_comap_le.mpr le_rfl)
  exact (aug_meas (P:=P) hm (EventuallyEq.symm he)).comap_le

/-- The natural filtration used by StrongSolution, at every real time.
Right continuation is retained; no right continuity of the raw code is assumed. -/
theorem natural_eq_code (s : ℝ≥0) :
    W.naturalFiltration s = ⨅ t > s, aug P (MeasurableSpace.comap (pastN t ∘ code W) inferInstance) := by
  unfold WhiteNoise.naturalFiltration
  rw [Filtration.rightCont_eq]
  congr 1
  funext t
  rw [← aug_raw W t,aug_join]
  rfl

variable {Ξ : Type*} [m' : MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    [Q.IsComplete] {X : Ξ → State} (hx : Measurable X) {W}

theorem reconstructed_code (h : SameNoise W Q (fun ω => (X ω).2)) (hi : Compatible Q X) :
    code (reconstruct hx h hi) =ᵐ[Q] fun ω => (X ω).2 := by
  let R := reconstruct hx h hi
  have he (i : ℕ) (t : ℝ≥0) :
      ∀ᵐ ω ∂Q, code R ω i t = (X ω).2 i t := by
    let A := (dictionary i).rectangle 0 t
    have hm : Measurable (fun z : NoisePaths => z i t) :=
      ((continuous_eval_const t).comp (continuous_apply i)).measurable
    have eq := h.eq hx.snd (decode_measurable W A) hm
      ((decode_ae W A).trans (globalNoise_ae W (dictionary i) t).symm)
    exact (globalNoise_ae R (dictionary i) t).trans eq
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    he i (TopologicalSpace.denseSeq ℝ≥0 j)] with ω hw
  funext i
  exact ContinuousMap.ext fun t => congrFun ((TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer
    (code R ω i).continuous ((X ω).2 i).continuous (funext (hw i))) t

theorem natural_reconstructed (h : SameNoise W Q (fun ω => (X ω).2)) (hi : Compatible Q X)
    (s : ℝ≥0) :
    (reconstruct hx h hi).naturalFiltration s =
      ⨅ t > s, aug Q (MeasurableSpace.comap (fun ω => pastN t (X ω).2) inferInstance) := by
  rw [natural_eq_code]
  congr 1
  funext t
  have he : (pastN t ∘ code (reconstruct hx h hi)) =ᵐ[Q] fun ω => pastN t (X ω).2 :=
    (reconstructed_code hx h hi).mono fun ω hw => congrArg (pastN t) hw
  have le {u v : Ξ → NoisePaths} (e : u =ᵐ[Q] v) :
      aug Q (MeasurableSpace.comap u inferInstance) ≤ aug Q (MeasurableSpace.comap v inferInstance) :=
    aug_extend _ (aug_meas (measurable_iff_comap_le.mpr le_rfl) e).comap_le
  rw [le_antisymm (le he) (le he.symm)]

end SheTheorem.JointLaw
