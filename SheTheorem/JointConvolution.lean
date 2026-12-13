module

public import SheTheorem.ConvolutionRepresentative

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.WeightedConvolution

theorem measurable_delayed_sites (s : ℝ≥0) :
    Measurable (fun z : (ℝ≥0 × ℝ) × (ℝ × ℝ) =>
      delayedConvolutionKernel s z.1.1 z.1.2 z.2) := by
  unfold delayedConvolutionKernel convolutionKernel heatKernel
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd.fst)
    (Measurable.ite ((measurableSet_lt measurable_const measurable_snd.fst).inter
      (measurableSet_lt measurable_snd.fst
        (measurable_coe_nnreal_real.comp measurable_fst.fst))) ?_ measurable_const) measurable_const
  refine Measurable.ite (measurableSet_lt measurable_const
    ((measurable_coe_nnreal_real.comp measurable_fst.fst).sub measurable_snd.fst)) ?_ measurable_const
  fun_prop

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {B : SolutionField Ω} {s r : ℝ≥0}

def sites (P : Measure Ω) (B : SolutionField Ω) (s : ℝ≥0) : Set (ℝ≥0 × ℝ) :=
  {p | HeatDomain P B s p.1 p.2}

theorem measurable_sites (h : PredictableField F B) (s : ℝ≥0) :
    MeasurableSet (sites P B s) := by
  have he : sites P B s = {p : ℝ≥0 × ℝ | energy P B s p.1 p.2 ≠ ∞} := by
    ext p
    exact domain_iff h _
  rw [he]
  exact (measurable_energy (P := P) h s) (measurableSet_singleton ∞).compl

private def siteK (p : sites P B s) := delayedConvolutionKernel s p.val.1 p.val.2

omit [IsProbabilityMeasure P] in
private theorem site_eq (p : sites P B s) :
    zeroExtendField (heatIntegrand B s p.val.1 p.val.2) =
      fun z => siteK p (z.1,z.2.2) * zeroExtendField B z := by
  funext z
  unfold zeroExtendField
  split
  · next hz => simp only [heatIntegrand,siteK,Real.coe_toNNReal _ hz]
  · simp

private theorem site_representative (W : WhiteNoise P F) (h : PredictableField F B) (s : ℝ≥0) :
    ∃ X : sites P B s → Ω → ℝ, Measurable (Function.uncurry X) ∧
      ∀ p, X p =ᵐ[P] (stochasticConvolution W h p.property : Ω → ℝ) := by
  let π (z : ℝ × Ω × ℝ) := (z.1,z.2.2)
  let K : sites P B s → ℝ × ℝ → ℝ := siteK
  have hp : Measurable π := measurable_fst.prodMk measurable_snd.snd
  have hm : Measurable (Function.uncurry K) :=
    (measurable_delayed_sites s).comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  let L (p : sites P B s) := (heatDomain_iff_memLp h).mp p.property
  have hf (p : sites P B s) : MemLp (fun z => K p (π z) * zeroExtendField B z) 2
      (volume.prod (P.prod volume)) := by
    change MemLp (fun z => siteK p (z.1,z.2.2) * zeroExtendField B z) _ _
    rw [← site_eq]
    exact L p
  have he (p : sites P B s) : (L p).toLp _ = (hf p).toLp _ :=
    MemLp.toLp_congr _ _ (Eventually.of_forall fun z => congrFun (site_eq p) z)
  refine version_of_multiplier hp h.measurable_zeroExtend K hm hf
    (fun p => stochasticConvolution W h p.property) ?_
  intro p q
  rw [← he p, ← he q]
  unfold stochasticConvolution predictableIntegral
  rw [dist_eq_norm,← map_sub,LinearIsometry.norm_map,dist_eq_norm]
  rfl

/-- Joint measurability in observation time, spatial point and sample.
Each valid site is represented with its own P-null exception. -/
structure IsVersion (W : WhiteNoise P F) (h : PredictableField F B) (s : ℝ≥0)
    (X : (ℝ≥0 × ℝ) → Ω → ℝ) : Prop where
  measurable : Measurable (Function.uncurry X)
  agrees : ∀ (r : ℝ≥0) (x : ℝ) (hd : HeatDomain P B s r x),
    X (r,x) =ᵐ[P] (stochasticConvolution W h hd : Ω → ℝ)

theorem exists_version (W : WhiteNoise P F) (h : PredictableField F B) (s : ℝ≥0) :
    ∃ X, IsVersion W h s X := by
  classical
  obtain ⟨Y,hY,hrep⟩ := site_representative W h s
  let D := sites P B s
  let A : Set ((ℝ≥0 × ℝ) × Ω) := Prod.fst ⁻¹' D
  let X (p : ℝ≥0 × ℝ) (ω : Ω) := if hp : p ∈ D then Y ⟨p,hp⟩ ω else 0
  refine ⟨X,?_,fun r x hd => ?_⟩
  · have ha : MeasurableSet A := measurable_fst (measurable_sites h s)
    have hy : Measurable (fun z : A => Y ⟨z.val.1,z.property⟩ z.val.2) :=
      hY.comp ((measurable_subtype_coe.fst.subtype_mk).prodMk measurable_subtype_coe.snd)
    exact hy.dite (measurable_const (a := (0:ℝ))) ha
  · have hp : (r,x) ∈ D := hd
    simpa only [X,dite_eq_left hp] using hrep ⟨(r,x),hp⟩

end SheTheorem.WeightedConvolution
