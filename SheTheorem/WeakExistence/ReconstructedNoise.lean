module
public import SheTheorem.WeakExistence.CompatibilityLimit

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw
open Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)

variable {Ξ : Type*} [m' : MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {N : Ξ → NoisePaths} {X : Ξ → State}

def SameNoise (W : WhiteNoise P F) (Q : Measure Ξ) (N : Ξ → NoisePaths) :=
  Q.map N = P.map (code W)

variable [F.IsComplete P] {W}

omit [IsProbabilityMeasure Q] in
theorem SameNoise.eq (h : SameNoise W Q N) (hn : Measurable N)
    {g f : NoisePaths → ℝ} (hg : Measurable g) (hf : Measurable f)
    (he : g ∘ code W =ᵐ[P] f ∘ code W) : g ∘ N =ᵐ[Q] f ∘ N := by
  have hm := measurableSet_eq_fun hg hf
  apply (ae_map_iff hn.aemeasurable hm).mp
  rw [show Q.map N = _ from h]
  exact (ae_map_iff (noiseCoordinates_measurable W dictionary).aemeasurable hm).mpr he

omit [IsProbabilityMeasure Q] in
theorem SameNoise.readPast (h : SameNoise W Q N) (hn : Measurable N)
    (s : ℝ≥0) (A : NoiseSet) (ha : ∀ p ∈ A.carrier, p.1 ≤ (s:ℝ)) :
    Measurable[aug Q (MeasurableSpace.comap (pastN s ∘ N) inferInstance)] (decode W A ∘ N) := by
  obtain ⟨g,hg,he⟩ := (read_past W s A ha).get
  have hi := h.eq hn (decode_measurable W A) (hg.comp (continuous_pastN s).measurable)
    ((decode_ae W A).trans (EventuallyEq.symm he))
  exact aug_meas (hg.comp (measurable_iff_comap_le.mpr le_rfl)) hi

omit [IsProbabilityMeasure Q] in
theorem SameNoise.readAfter (h : SameNoise W Q N) (hn : Measurable N)
    (s : ℝ≥0) (A : NoiseSet) (ha : ∀ p ∈ A.carrier, (s:ℝ) < p.1) :
    Measurable[aug Q (MeasurableSpace.comap (after s ∘ N) inferInstance)] (decode W A ∘ N) := by
  obtain ⟨g,hg,he⟩ := (read_future W s A ha).get
  have hi := h.eq hn (decode_measurable W A) (hg.comp (after_cont s).measurable)
    ((decode_ae W A).trans (EventuallyEq.symm he))
  exact aug_meas (hg.comp (measurable_iff_comap_le.mpr le_rfl)) hi

omit [IsProbabilityMeasure Q] in
theorem SameNoise.gaussian (h : SameNoise W Q N) (hn : Measurable N)
    (n : ℕ) (A : Fin n → NoiseSet) (c : Fin n → ℝ) :
    ∃ v : ℝ≥0, (v : ℝ) = ∑ i, ∑ j, c i * c j * volume.real ((A i).carrier ∩ (A j).carrier) ∧
      Q.map (fun ω => ∑ i, c i * decode W (A i) (N ω)) = gaussianReal 0 v := by
  obtain ⟨v,hv,hl⟩ := W.gaussian n A c
  let g (z : NoisePaths) := ∑ i, c i * decode W (A i) z
  have hg : Measurable g :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (decode_measurable W _)
  refine ⟨v,hv,?_⟩
  change Q.map (g ∘ N) = _
  rw [← Measure.map_map hg hn,show Q.map N = _ from h,
    Measure.map_map hg (noiseCoordinates_measurable W dictionary),← hl]
  apply Measure.map_congr
  filter_upwards [ae_all_iff.mpr fun i => decode_ae W (A i)] with ω hw
  exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (hw i)

variable [Q.IsComplete] (hx : Measurable X)

omit [IsProbabilityMeasure Q] in
theorem field_predictable :
    PredictableField (usual Q hx) (readPath (fun ω => (X ω).1)) := by
  apply Strip.predictable_of_continuous
  · exact fun ω => CTem.continuous_path_eval (X ω).1.continuous
  intro t x
  have hc : Continuous (fun z : State => z.1 t x) :=
    CTem.continuous_joint_eval.comp (((continuous_eval_const t).comp continuous_fst).prodMk
      (continuous_const (y:=x)))
  have hm := hc.measurable.comp (history_meas (P:=Q) hx t)
  simpa only [Function.comp_def,past,ContinuousMap.coe_mk,min_self,readPath] using hm

/-- The decoder only depends on the original noise law and the coordinate paths.
The filtration on the target space includes the stopped solution as well. -/
def reconstruct (h : SameNoise W Q (fun ω => (X ω).2)) (hi : Compatible Q X) :
    WhiteNoise Q (usual Q hx) where
  value A ω := decode W A (X ω).2
  measurable A := (decode_measurable W A).comp hx.snd
  gaussian := h.gaussian hx.snd
  past s A ha := by
    have hm : MeasurableSpace.comap (fun ω => pastN s (X ω).2) inferInstance ≤
        MeasurableSpace.comap (past s ∘ X) inferInstance := by
      apply measurable_iff_comap_le.mp
      exact measurable_snd.comp (measurable_iff_comap_le.mpr le_rfl)
    exact (h.readPast hx.snd s A ha).mono ((aug_mono Q hm).trans
      ((history Q hx).le_rightCont s)) le_rfl
  future s := by
    apply indep_of_indep_of_le (aug_indep (hi.usual_indep hx s)) (le_aug _ _)
    exact iSup_le fun A => (h.readAfter hx.snd s A.val A.property).comap_le

theorem reconstruct_increment (h : SameNoise W Q (fun ω => (X ω).2)) (hi : Compatible Q X)
    (i : ℕ) {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ ω ∂Q, (X ω).2 i t - (X ω).2 i s =
      (reconstruct hx h hi).value ((dictionary i).rectangle s t) ω := by
  have hm (r : ℝ≥0) : Measurable (fun z : NoisePaths => z i r) :=
    (continuous_eval_const r |>.comp (continuous_apply i)).measurable
  exact h.eq hx.snd ((hm t).sub (hm s)) (decode_measurable W _)
    ((show (fun ω => code W ω i t - code W ω i s) =ᵐ[P] _ from code_increment W i hst).trans
      (decode_ae W _).symm)

end SheTheorem.JointLaw
