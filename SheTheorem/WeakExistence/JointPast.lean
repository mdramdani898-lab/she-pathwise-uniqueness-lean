module
public import SheTheorem.WeakExistence.NoiseDecode
public import Mathlib.Probability.Independence.BoundedContinuousFunction

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw
open Picard
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)

/-- Adjoin ambient null sets, even if a smaller sigma algebra does not detect them. -/
@[instance_reducible] def aug (P : Measure Ω) (a : MeasurableSpace Ω) : MeasurableSpace Ω where
  MeasurableSet' s := ∃ t, MeasurableSet[a] t ∧ s =ᵐ[P] t
  measurableSet_empty := ⟨∅,.empty,.rfl⟩
  measurableSet_compl := by
    rintro s ⟨t,ht,he⟩
    exact ⟨tᶜ,ht.compl,ae_eq_set_compl_compl.mpr he⟩
  measurableSet_iUnion := by
    intro u h
    choose v hv he using h
    refine ⟨⋃ n, v n,.iUnion hv,?_⟩
    filter_upwards [ae_all_iff.mpr he] with ω hw
    change ω ∈ ⋃ i, u i ↔ ω ∈ ⋃ i, v i
    simp only [mem_iUnion, hw]



omit [IsProbabilityMeasure P] in
theorem le_aug (P : Measure Ω) (a : MeasurableSpace Ω) : a ≤ aug P a :=
  fun s hs => ⟨s,hs,.rfl⟩

omit [IsProbabilityMeasure P] in
theorem aug_mono (P : Measure Ω) {a b : MeasurableSpace Ω} (h : a ≤ b) : aug P a ≤ aug P b := by
  rintro _ ⟨s,hs,he⟩
  exact ⟨s,h _ hs,he⟩

omit [IsProbabilityMeasure P] in
theorem aug_le [P.IsComplete] {a : MeasurableSpace Ω} (h : a ≤ m) : aug P a ≤ m := by
  rintro s ⟨t,ht,he⟩
  exact NullMeasurableSet.measurable_of_complete (μ:=P) ⟨t,h _ ht,he⟩

omit [IsProbabilityMeasure P] in
theorem aug_meas {a : MeasurableSpace Ω} {E : Type*} [MeasurableSpace E] {g f : Ω → E}
    (hg : Measurable[a] g) (he : f =ᵐ[P] g) : Measurable[aug P a] f := by
  intro S hS
  refine ⟨_,hg hS,?_⟩
  filter_upwards [he] with ω hw
  exact iff_of_eq (congrArg (fun x => x ∈ S) hw)

omit [IsProbabilityMeasure P] in
theorem aug_indep {a b : MeasurableSpace Ω} (h : Indep a b P) : Indep (aug P a) (aug P b) P := by
  rw [Indep_iff] at h ⊢
  rintro s t ⟨u,hu,he⟩ ⟨v,hv,hf⟩
  rw [measure_congr (ae_eq_set_inter he hf),measure_congr he,measure_congr hf,h u v hu hv]

/-- Independence of the entire stopped pair and the entire sequence of
future increments, at each deterministic real time. -/
def Compatible (P : Measure Ω) (X : Ω → State) :=
  ∀ s, IndepFun (past s ∘ X) (fun ω => after s (X ω).2) P

theorem measurable_field_of_eval {Y : Ω → FieldPath}
    (h : ∀ t x, Measurable fun ω => Y ω t x) : Measurable Y := by
  let d := TopologicalSpace.denseSeq (ℝ≥0 × ℝ)
  let e (p : FieldPath) (i : ℕ) := p (d i).1 (d i).2
  have hc : Continuous e := continuous_pi fun i =>
    CTem.continuous_joint_eval.comp ((continuous_eval_const (d i).1).prodMk
      (continuous_const (y := (d i).2)))
  have hi : Function.Injective e := by
    intro p q he
    have eq := (TopologicalSpace.denseRange_denseSeq (ℝ≥0 × ℝ)).equalizer
      (CTem.continuous_path_eval p.continuous) (CTem.continuous_path_eval q.continuous) he
    exact ContinuousMap.ext fun t => CTem.ext fun x => congrFun eq (t,x)
  exact (hc.measurable.measurableEmbedding hi).measurable_comp_iff.mp
    (Measurable.of_eval fun i => h _ _)

private theorem noise_eval {N : Ω → NoisePaths} (he : ∀ i t, Measurable (fun ω => N ω i t)) :
    Measurable N := Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr (he i)

theorem future_meas (s : ℝ≥0) :
    Measurable[aug P (futureNoise W.value s)] (after s ∘ code W) := by
  refine noise_eval (m:=aug P (futureNoise W.value s)) (N:=after s ∘ code W) ?_
  intro i t
  let A := (dictionary i).rectangle s (max t s)
  have hm : Measurable[futureNoise W.value s] (W.value A) :=
    measurable_iff_comap_le.mpr (le_iSup (fun B : {B : NoiseSet // ∀ p ∈ B.carrier, (s:ℝ) < p.1} =>
      MeasurableSpace.comap (W.value B.val) inferInstance) ⟨A,fun _ hp => hp.1.1⟩)
  exact aug_meas (P:=P) hm (code_increment W i (le_max_right t s))

theorem past_meas [F.IsComplete P] {Y : Ω → FieldPath}
    (hy : PredictableField F (readPath Y)) (s : ℝ≥0) :
    Measurable[F s] (past s ∘ (fun ω => (Y ω,code W ω))) := by
  have he (t : ℝ≥0) (x : ℝ) : Measurable[F s] (fun ω => Y ω (min t s) x) := by
    have hm := hy.measurable_section (min t s)
    apply Measurable.mono _ (F.mono (min_le_right t s)) le_rfl
    let : MeasurableSpace Ω := F (min t s)
    exact hm.comp (measurable_id.prodMk (measurable_const (a:=x)))
  have hn (i : ℕ) (t : ℝ≥0) : Measurable[F s] (fun ω => code W ω i (min t s)) :=
    (globalNoise_measurable W (dictionary i) _).mono (F.mono (min_le_right t s)) le_rfl
  exact (measurable_field_of_eval (Y:=fun ω => (past s (Y ω,code W ω)).1) he).prodMk
    (noise_eval (m:=F s) (N:=pastN s ∘ code W) hn)

theorem compatible_source [F.IsComplete P] {Y : Ω → FieldPath}
    (hy : PredictableField F (readPath Y)) : Compatible P (fun ω => (Y ω,code W ω)) := by
  intro s
  exact indep_of_indep_of_le (aug_indep (W.future s))
    ((past_meas W hy s).comap_le.trans (le_aug P _)) (future_meas W s).comap_le

variable {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} {X : Ω → State} {Y : Ξ → State}

theorem Compatible.transfer [IsProbabilityMeasure Q] (h : Compatible P X) (hx : Measurable X) (hy : Measurable Y)
    (he : Q.map Y = P.map X) : Compatible Q Y := by
  intro s
  have hm := (continuous_past s).measurable
  have hn : Measurable (fun z : State => after s z.2) := (after_cont s).measurable.comp measurable_snd
  have eq {E : Type} [MeasurableSpace E] {g : State → E} (hg : Measurable g) :
      Q.map (g ∘ Y) = P.map (g ∘ X) := by rw [← Measure.map_map hg hy,he,Measure.map_map hg hx]
  apply (indepFun_iff_map_prod_eq_prod_map_map (hm.comp hy).aemeasurable (hn.comp hy).aemeasurable).mpr
  exact (eq (hm.prodMk hn)).trans (((indepFun_iff_map_prod_eq_prod_map_map
    (hm.comp hx).aemeasurable (hn.comp hx).aemeasurable).mp (h s)).trans
      (congrArg₂ Measure.prod (eq hm).symm (eq hn).symm))

end SheTheorem.JointLaw
