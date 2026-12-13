module
public import SheTheorem.WeakExistence.JointPast

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw
open Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)

open Measure
open scoped BoundedContinuousFunction

/-- Closure of independence by bounded continuous tests. The variables can be
entire stopped paths, using the Borel sigma algebra of compact convergence. -/
theorem indep_limit {G H ι : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [HasOuterApproxClosed G] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    [HasOuterApproxClosed H] {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {X : ι → Ω → G} {Y : ι → Ω → H} {U : Ω → G} {V : Ω → H}
    (hx : ∀ i, Measurable (X i)) (hy : ∀ i, Measurable (Y i))
    (hu : Measurable U) (hv : Measurable V)
    (ht : ∀ᵐ ω ∂P, Tendsto (fun i => X i ω) l (𝓝 (U ω)))
    (hs : ∀ᵐ ω ∂P, Tendsto (fun i => Y i ω) l (𝓝 (V ω)))
    (hi : ∀ᶠ i in l, IndepFun (X i) (Y i) P) : IndepFun U V P := by
  apply indepFun_of_bcf hu.aemeasurable hv.aemeasurable
  intro f g
  have mf (i) := (f.continuous.measurable.comp (hx i)).aestronglyMeasurable (μ:=P)
  have mg (i) := (g.continuous.measurable.comp (hy i)).aestronglyMeasurable (μ:=P)
  have hf : ∀ᵐ ω ∂P, Tendsto (fun i => f (X i ω)) l (𝓝 (f (U ω))) :=
    ht.mono fun _ h => (f.continuous.tendsto _).comp h
  have hg : ∀ᵐ ω ∂P, Tendsto (fun i => g (Y i ω)) l (𝓝 (g (V ω))) :=
    hs.mono fun _ h => (g.continuous.tendsto _).comp h
  have af := tendsto_integral_filter_of_norm_le_const (F:=fun i => f ∘ X i)
    (f:=f ∘ U) (Eventually.of_forall mf)
    ⟨‖f‖,Eventually.of_forall fun i => ae_of_all _ fun ω => f.norm_coe_le_norm _⟩ hf
  have ag := tendsto_integral_filter_of_norm_le_const (F:=fun i => g ∘ Y i)
    (f:=g ∘ V) (Eventually.of_forall mg)
    ⟨‖g‖,Eventually.of_forall fun i => ae_of_all _ fun ω => g.norm_coe_le_norm _⟩ hg
  have ab := tendsto_integral_filter_of_norm_le_const (F:=fun i => (f ∘ X i) * (g ∘ Y i))
    (f:=(f ∘ U) * (g ∘ V)) (μ:=P) (l:=l) (Eventually.of_forall fun i => (mf i).mul (mg i))
    ⟨‖f‖*‖g‖,Eventually.of_forall fun i => ae_of_all _ fun ω =>
      (norm_mul_le (f (X i ω)) (g (Y i ω))).trans (mul_le_mul (f.norm_coe_le_norm _)
        (g.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))⟩
    ((hf.and hg).mono fun _ h => h.1.mul h.2)
  apply tendsto_nhds_unique ab
  apply (af.mul ag).congr'
  filter_upwards [hi] with i hh
  exact ((hh.comp f.continuous.measurable g.continuous.measurable).integral_mul_eq_mul_integral
    (mf i) (mg i)).symm

theorem Compatible.limit {X : ℕ → Ω → State} {Y : Ω → State}
    (hx : ∀ i, Measurable (X i)) (hy : Measurable Y)
    (ht : ∀ᵐ ω ∂P, Tendsto (fun i => X i ω) atTop (𝓝 (Y ω)))
    (hi : ∀ i, Compatible P (X i)) : Compatible P Y := by
  intro s
  have hf := continuous_past s
  have hg : Continuous (fun z : State => after s z.2) := (after_cont s).comp continuous_snd
  exact indep_limit (fun i => hf.measurable.comp (hx i)) (fun i => hg.measurable.comp (hx i))
    (hf.measurable.comp hy) (hg.measurable.comp hy)
    (ht.mono fun _ h => (hf.tendsto _).comp h) (ht.mono fun _ h => (hg.tendsto _).comp h)
    (Eventually.of_forall fun i => hi i s)

variable {X : Ω → State}

def history (P : Measure Ω) [P.IsComplete] (hx : Measurable X) : Filtration ℝ≥0 m where
  seq s := aug P (MeasurableSpace.comap (past s ∘ X) inferInstance)
  mono' := by
    intro s t hst
    apply aug_mono
    apply measurable_iff_comap_le.mp
    have he : past s ∘ X = past s ∘ (past t ∘ X) := by
      funext ω
      apply Prod.ext
      · apply ContinuousMap.ext
        intro r
        exact congrArg (X ω).1 (min_eq_left ((min_le_right r s).trans hst)).symm
      · funext i
        apply ContinuousMap.ext
        intro r
        exact congrArg ((X ω).2 i) (min_eq_left ((min_le_right r s).trans hst)).symm
    rw [he]
    exact (continuous_past s).measurable.comp (measurable_iff_comap_le.mpr le_rfl)
  le' s := aug_le ((continuous_past s).measurable.comp hx).comap_le

variable [P.IsComplete] (hx : Measurable X)
def usual (P : Measure Ω) [P.IsComplete] (hx : Measurable X) := (history P hx).rightCont

instance usual_rc : (usual P hx).IsRightContinuous := by unfold usual; infer_instance
instance usual_complete : (usual P hx).IsComplete P := by
  constructor
  intro A hA s
  apply (history P hx).le_rightCont s
  exact ⟨∅,@MeasurableSet.empty Ω (MeasurableSpace.comap (past s ∘ X) inferInstance),ae_eq_empty.mpr hA⟩

omit [IsProbabilityMeasure P] in
theorem history_meas (s : ℝ≥0) : Measurable[usual P hx s] (past s ∘ X) :=
  measurable_iff_comap_le.mpr ((le_aug P _).trans ((history P hx).le_rightCont s))

theorem Compatible.usual_indep (h : Compatible P X) (s : ℝ≥0) :
    Indep (usual P hx s) (MeasurableSpace.comap (fun ω => after s (X ω).2) inferInstance) P := by
  rw [Indep_iff]
  intro A B ha hb
  let u := A.indicator (1 : Ω → ℝ)
  let R (t : ℝ≥0) (ω : Ω) := after t (X ω).2
  have hm : Measurable u := measurable_one.indicator (usual P hx |>.le s _ ha)
  have hr (t) : Measurable (R t) := (after_cont t).measurable.comp hx.snd
  have hi : ∀ᶠ t in 𝓝[>] s, IndepFun u (R t) P := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hst : usual P hx s ≤ history P hx t := by
      rw [usual,Filtration.rightCont_eq]
      exact iInf₂_le t ht
    have hu : Measurable[history P hx t] u := by
      let : MeasurableSpace Ω := history P hx t
      exact measurable_one.indicator (hst _ ha)
    exact indep_of_indep_of_le (aug_indep (h t)) hu.comap_le (le_aug P _)
  have he : IndepFun u (R s) P := by
    apply indep_limit (fun _ => hm) hr hm (hr s) _ _ hi
    · exact ae_of_all _ fun _ => tendsto_const_nhds
    · exact ae_of_all _ fun ω => (continuous_after.comp
        (continuous_id'.prodMk (continuous_const (y := (X ω).2)))).continuousWithinAt
  exact (IndepSets_iff _ _ _).mp (IndepFun.singleton_indepSets_of_indicator (A:=A) he) A B (mem_singleton _) hb

end SheTheorem.JointLaw
