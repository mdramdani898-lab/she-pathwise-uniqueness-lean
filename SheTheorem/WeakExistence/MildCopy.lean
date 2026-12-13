module
public import SheTheorem.WeakExistence.WalshLaw

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw
open Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {Y : Ω → FieldPath}

variable {Ξ : Type*} [m' : MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 m'} {U : WhiteNoise Q G} {Z : Ξ → FieldPath}

theorem Copy.mem (h : Copy W Y U Z) {H : SolutionField FieldPath}
    (hh : PredictableField pathF H)
    (hm : MemLp (zeroExtendField (pullField Y H)) 2 (volume.prod (P.prod volume))) :
    MemLp (zeroExtendField (pullField Z H)) 2 (volume.prod (Q.prod volume)) := by
  have mp : MeasurePreserving Y P (P.map Y) := ⟨measurable_path h.src,rfl⟩
  have mq : MeasurePreserving Z Q (P.map Y) := ⟨measurable_path h.dst,h.paths.symm⟩
  exact (plane_mem mq hh).mp ((plane_mem mp hh).mpr hm)

variable [F.IsRightContinuous] [G.IsRightContinuous]

theorem Copy.mild (h : Copy W Y U Z) {b σ : Coefficient} {f : CTem} {T : ℝ≥0}
    (hb : Measurable b) (hs : Measurable σ) (hm : FieldMild b σ W f T (readPath Y)) :
    FieldMild b σ U f T (readPath Z) := by
  obtain ⟨hp,he⟩ := hm
  have hp' := predictable_apply hs h.dst
  refine ⟨hp',fun q => ?_⟩
  obtain ⟨hi,d,eq⟩ := he q
  let D := applyField b (readPath (id : FieldPath → FieldPath))
  have hd := measurable_integrand (predictable_apply hb canonical_predictable) q.1 q.2
  have hmD : MeasurableSet {y | Integrable (integrand q.1 q.2 D y) volume} :=
    measurableSet_integrable hd.stronglyMeasurable
  have my := measurable_path h.src
  have mz := measurable_path h.dst
  have hd' : ∀ᵐ y ∂Q.map Z, Integrable (integrand q.1 q.2 D y) volume := by
    rw [← h.paths]
    exact (ae_map_iff my.aemeasurable hmD).mpr hi
  have hs' := (predictable_apply hs canonical_predictable).heatIntegrand 0 q.1 q.2
  have d' : HeatDomain Q (applyField σ (readPath Z)) 0 q.1 q.2 :=
    (heatDomain_iff_memLp hp').mpr (h.mem hs' ((heatDomain_iff_memLp hp).mp d))
  refine ⟨(ae_map_iff mz.aemeasurable hmD).mp hd',d',?_⟩
  have law : P.map (fun ω => (Y ω,stochasticConvolution W hp d ω)) =
      Q.map (fun u => (Z u,stochasticConvolution U hp' d' u)) :=
    h.walsh hs' (hp.heatIntegrand ..) (hp'.heatIntegrand ..)
      ((heatDomain_iff_memLp hp).mp d) ((heatDomain_iff_memLp hp').mp d')
  have md : Measurable (driftValue q.1 q.2 D) :=
    hd.stronglyMeasurable.integral_prod_right'.measurable
  have mx : Measurable (fun y : FieldPath => y q.1 q.2) :=
    (CTem.continuous_joint_eval.comp ((continuous_eval_const q.1.val).prodMk
      (continuous_const (y:=q.2)))).measurable
  have ms : MeasurableSet {z : FieldPath × ℝ |
      z.1 q.1 q.2 = initial f q.1 q.2 + (driftValue q.1 q.2 D z.1 + z.2)} :=
    measurableSet_eq_fun (mx.comp measurable_fst)
      (measurable_const.add ((md.comp measurable_fst).add measurable_snd))
  have m₁ := my.prodMk (Lp.stronglyMeasurable (stochasticConvolution W hp d)).measurable
  have m₂ := mz.prodMk (Lp.stronglyMeasurable (stochasticConvolution U hp' d')).measurable
  apply (ae_map_iff m₂.aemeasurable ms).mp
  rw [← law]
  exact (ae_map_iff m₁.aemeasurable ms).mpr eq

end SheTheorem.JointLaw
