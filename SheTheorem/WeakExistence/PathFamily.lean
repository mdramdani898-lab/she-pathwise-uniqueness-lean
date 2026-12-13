module
public import SheTheorem.WeakExistence.TemperedFamily
public import SheTheorem.WeakExistence.Skorokhod

@[expose] public section
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal SheTheorem.JointLaw
noncomputable section
namespace SheTheorem.Picard

abbrev FieldPath := C(ℝ≥0, CTem)
def readPath {Ω : Type*} (v : Ω → FieldPath) : SolutionField Ω :=
  fun t ω x => v ω t x

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {f : CTem}
    {b σ : Coefficient} {γ : ℝ} {φ : StateMollifier}

/-- Countably many evaluations separate continuous paths, with exactly the
Borel structure of the joint law used in the Skorokhod theorem. -/
theorem measurable_path {v : Ω → FieldPath} (h : PredictableField F (readPath v)) :
    Measurable v := by
  let d := denseSeq (ℝ≥0 × ℝ)
  let e (p : FieldPath) (i : ℕ) := p (d i).1 (d i).2
  have hc : Continuous e := continuous_pi fun i =>
    CTem.continuous_joint_eval.comp ((continuous_eval_const (d i).1).prodMk
      (continuous_const (y := (d i).2)))
  have hi : Function.Injective e := by
    intro p q he
    have eq := (denseRange_denseSeq (ℝ≥0 × ℝ)).equalizer
      (CTem.continuous_path_eval p.continuous) (CTem.continuous_path_eval q.continuous) he
    exact ContinuousMap.ext fun t => CTem.ext fun x => congrFun eq (t,x)
  apply (hc.measurable.measurableEmbedding hi).measurable_comp_iff.mp
  apply Measurable.of_eval
  intro i
  let t := (d i).1
  have hm := h.measurable_section t
  suffices Measurable[F t] (fun ω => v ω t (d i).2) from this.mono (F.le _) le_rfl
  let : MeasurableSpace Ω := F t
  exact hm.comp (measurable_id.prodMk (measurable_const (a := (d i).2)))

/-- The regularized family consists of actual random paths. The same paths
satisfy the equation at each deterministic site on every finite horizon. -/
theorem regularized_paths [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)
    (h : ConditionHAt b σ γ) (hb : Measurable b) (hs : Measurable σ)
    (φ : StateMollifier) (f : CTem) :
    ∃ Y : ℕ → Ω → FieldPath, (∀ i, 0 < i → Measurable (Y i)) ∧
      ∀ T, FamilyAt b σ φ W f T (fun i => readPath (Y i)) := by
  classical
  obtain ⟨V,hv⟩ := global_continuous_family W h hb hs φ f
  let good (i : ℕ) (ω : Ω) := ∃ v : FieldPath, ∀ t x, v t x = V i t ω x
  let Y (i : ℕ) (ω : Ω) : FieldPath :=
    if hg : good i ω then hg.choose else ContinuousMap.const _ f
  have he (i : ℕ) (hi : 0 < i) : ∀ᵐ ω ∂P, ∀ t x, Y i ω t x = V i t ω x := by
    filter_upwards [Strip.ae_tempered hv hi] with ω hw
    simpa only [Y,dite_eq_left (show good i ω from hw)] using hw.choose_spec
  have hc (i : ℕ) (ω : Ω) :
      Continuous (fun p : ℝ≥0 × ℝ => readPath (Y i) p.1 ω p.2) :=
    CTem.continuous_path_eval (Y i ω).continuous
  have hp (i : ℕ) (hi : 0 < i) : PredictableField F (readPath (Y i)) := by
    apply predictable_of_modification (P:=P) (hc i)
    exact fun t x => ⟨_,(hv 0).predictable i hi,(he i hi).mono fun _ hw => hw t x⟩
  have hi (i : ℕ) (hn : 0 < i) (ω : Ω) (x : ℝ) : readPath (Y i) 0 ω x = f x := by
    unfold readPath Y
    split
    · next hg => exact (hg.choose_spec 0 x).trans ((hv 0).start i hn ω x)
    · rfl
  refine ⟨Y,fun i hn => measurable_path (hp i hn),fun T =>
    (hv T).change hb hs le_rfl (fun i _ => hc i) hp hi ?_⟩
  exact fun i hn q => (he i hn).mono fun _ hw => (hw q.1 q.2).symm

end SheTheorem.Picard
