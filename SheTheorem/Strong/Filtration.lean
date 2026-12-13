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

variable {X : Ω → Two}

def joint (P : Measure Ω) [P.IsComplete] (hx : Measurable X) : Filtration ℝ≥0 m where
  seq s := aug P (MeasurableSpace.comap (pairPast s ∘ X) inferInstance)
  mono' := by
    intro s t hst
    apply aug_mono
    apply measurable_iff_comap_le.mp
    have he : pairPast s ∘ X = pairPast s ∘ (pairPast t ∘ X) := by
      funext ω
      have e (r : ℝ≥0) : min (min r s) t = min r s := min_eq_left ((min_le_right r s).trans hst)
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · funext i
        exact ContinuousMap.ext fun r => congrArg ((X ω).1 i) (e r).symm
      · exact ContinuousMap.ext fun r => congrArg (X ω).2.1 (e r).symm
      exact ContinuousMap.ext fun r => congrArg (X ω).2.2 (e r).symm
    rw [he]
    exact (pairPast_meas s).comp (measurable_iff_comap_le.mpr le_rfl)
  le' s := aug_le ((pairPast_meas s).comp hx).comap_le

variable [P.IsComplete] (hx : Measurable X)
def filtration (P : Measure Ω) [P.IsComplete] (hx : Measurable X) := (joint P hx).rightCont

instance filtration_rc : (filtration P hx).IsRightContinuous := by unfold filtration; infer_instance
instance filtration_complete : (filtration P hx).IsComplete P := by
  constructor
  intro A hA s
  apply (joint P hx).le_rightCont s
  exact ⟨∅,@MeasurableSet.empty Ω (MeasurableSpace.comap (pairPast s ∘ X) inferInstance),ae_eq_empty.mpr hA⟩

omit [IsProbabilityMeasure P] in
theorem past_measurable (s : ℝ≥0) : Measurable[filtration P hx s] (pairPast s ∘ X) :=
  measurable_iff_comap_le.mpr ((le_aug P _).trans ((joint P hx).le_rightCont s))

def Both (P : Measure Ω) (X : Ω → Two) :=
  ∀ s, IndepFun (pairPast s ∘ X) (fun ω => after s (X ω).1) P

/-- Pass to the right-continuous joint past by taking limits of future paths. -/
theorem usual_indep (h : Both P X) (s : ℝ≥0) :
    Indep (filtration P hx s) (MeasurableSpace.comap (fun ω => after s (X ω).1) inferInstance) P := by
  rw [Indep_iff]
  intro A B ha hb
  let u := A.indicator (1 : Ω → ℝ)
  let R (t : ℝ≥0) (ω : Ω) := after t (X ω).1
  have hm : Measurable u := measurable_one.indicator (filtration P hx |>.le s _ ha)
  have hr (t) : Measurable (R t) := (after_cont t).measurable.comp hx.fst
  have hi : ∀ᶠ t in 𝓝[>] s, IndepFun u (R t) P := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hst : filtration P hx s ≤ joint P hx t := by
      rw [filtration,Filtration.rightCont_eq]
      exact iInf₂_le t ht
    have hu : Measurable[joint P hx t] u := by
      let : MeasurableSpace Ω := joint P hx t
      exact measurable_one.indicator (hst _ ha)
    exact indep_of_indep_of_le (aug_indep (h t)) hu.comap_le (le_aug P _)
  have he : IndepFun u (R s) P := by
    apply indep_limit (fun _ => hm) hr hm (hr s) _ _ hi
    · exact ae_of_all _ fun _ => tendsto_const_nhds
    · exact ae_of_all _ fun ω => (continuous_after.comp
        (continuous_id'.prodMk (continuous_const (y := (X ω).1)))).continuousWithinAt
  exact (IndepSets_iff _ _ _).mp (IndepFun.singleton_indepSets_of_indicator (A:=A) he) A B (mem_singleton _) hb

omit [IsProbabilityMeasure P] in
theorem predictable (p : Two → FieldPath) (mp : Measurable p)
    (e : ∀ z s, p (pairPast s z) s = p z s) :
    PredictableField (filtration P hx) (readPath (p ∘ X)) := by
  apply Strip.predictable_of_continuous
  · exact fun ω => CTem.continuous_path_eval (p (X ω)).continuous
  intro t x
  have hc : Continuous (fun z : FieldPath => z t x) :=
    CTem.continuous_joint_eval.comp ((continuous_eval_const t).prodMk (continuous_const (y:=x)))
  have hm := hc.measurable.comp (mp.comp (past_measurable (P:=P) hx t))
  simpa only [Function.comp_def,e,readPath] using hm

variable {Ξ : Type*} [m' : MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 m'} [G.IsComplete Q] {U : WhiteNoise Q G}

/-- A single Gaussian random measure decoded from the base of the two copies. -/
def noise (h : SameNoise U P (fun ω => (X ω).1)) (hi : Both P X) :
    WhiteNoise P (filtration P hx) where
  value A ω := decode U A (X ω).1
  measurable A := (decode_measurable U A).comp hx.fst
  gaussian := h.gaussian hx.fst
  past s A ha := by
    have hm : MeasurableSpace.comap (fun ω => pastN s (X ω).1) inferInstance ≤
        MeasurableSpace.comap (pairPast s ∘ X) inferInstance := by
      apply measurable_iff_comap_le.mp
      exact measurable_fst.comp (measurable_iff_comap_le.mpr le_rfl)
    exact (h.readPast hx.fst s A ha).mono ((aug_mono P hm).trans
      ((joint P hx).le_rightCont s)) le_rfl
  future s := by
    apply indep_of_indep_of_le (aug_indep (usual_indep hx hi s)) (le_aug _ _)
    exact iSup_le fun A => (h.readAfter hx.fst s A.val A.property).comap_le

end SheTheorem.JointLaw.Twins
