module
public import SheTheorem.WeakExistence.StripSolution

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {α : PositiveExponent}
    {W : WhiteNoise P F} {U : space P F 2 T 0 α.val} {f : CTem}
    {B S : Source T} {H G : SolutionField Ω} {b σ : Coefficient}

def applyField (b : Coefficient) (H : SolutionField Ω) : SolutionField Ω :=
  fun t ω x => b (t,x,H t ω x)

theorem predictable_apply (hb : Measurable b) (h : PredictableField F H) :
    PredictableField F (applyField b H) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact hb.comp (((predictable_time (F := F)).comp measurable_fst).prodMk
    (measurable_snd.prodMk h))

/-- Pointwise mild equation with both integrands evaluated at the given field.
The exceptional event may depend on the deterministic observation site. -/
def FieldMild (b σ : Coefficient) (W : WhiteNoise P F) (f : CTem)
    (T : ℝ≥0) (H : SolutionField Ω) : Prop :=
  ∃ h : PredictableField F (applyField σ H), ∀ q : Site T,
    (∀ᵐ ω ∂P, Integrable (integrand q.1 q.2 (applyField b H) ω) volume) ∧
    ∃ d : HeatDomain P (applyField σ H) 0 q.1 q.2,
    (fun ω => H q.1 ω q.2) =ᵐ[P] fun ω =>
      initial f q.1 q.2 + (driftValue q.1 q.2 (applyField b H) ω +
      stochasticConvolution W h d ω)

private theorem drift_eq (hh : PredictableField F H) (hg : PredictableField F G)
    (he : ∀ p : Site T, (fun ω => H p.1 ω p.2) =ᵐ[P] fun ω => G p.1 ω p.2)
    (q : Site T) : ∀ᵐ ω ∂P, integrand q.1 q.2 H ω =ᵐ[volume] integrand q.1 q.2 G ω := by
  have hm := measurableSet_eq_fun (measurable_integrand hh q.1 q.2)
    (measurable_integrand hg q.1 q.2)
  have ha : ∀ᵐ ω ∂P, ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)),
      integrand q.1 q.2 H ω z = integrand q.1 q.2 G ω z := by
    apply (Measure.ae_ae_comm hm).mpr
    refine ae_of_all _ fun z => ?_
    by_cases ht : 0 < z.1 ∧ z.1 < (q.1.val : ℝ)
    · have ht' : z.1.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr
        (ht.2.le.trans (show (q.1.val:ℝ) ≤ T from q.1.property))
      filter_upwards [he (⟨_,ht'⟩,z.2)] with ω hw
      exact congrArg (convolutionKernel q.1 q.2 z * ·) hw
    · exact ae_of_all _ fun ω => by simp [integrand,convolutionKernel,ht]
  exact ha

private theorem convolution_eq (W : WhiteNoise P F) (hh : PredictableField F H)
    (hg : PredictableField F G)
    (he : ∀ p : Site T, (fun ω => H p.1 ω p.2) =ᵐ[P] fun ω => G p.1 ω p.2)
    (q : Site T) (d : HeatDomain P H 0 q.1 q.2) :
    ∃ d' : HeatDomain P G 0 q.1 q.2,
      stochasticConvolution W hh d = stochasticConvolution W hg d' := by
  let I (V : SolutionField Ω) := zeroExtendField (heatIntegrand V 0 q.1 q.2)
  have hm (V : SolutionField Ω) (hv : PredictableField F V) : Measurable (I V) :=
    (hv.heatIntegrand _ _ _).measurable_zeroExtend
  have ha : I H =ᵐ[volume.prod (P.prod volume)] I G := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hm H hh) (hm G hg))).mpr
    refine ae_of_all _ fun t => ?_
    have hs := measurableSet_eq_fun ((hm H hh).comp (measurable_const (a := t) |>.prodMk
      measurable_id)) ((hm G hg).comp (measurable_const (a := t) |>.prodMk measurable_id))
    apply (Measure.ae_prod_iff_ae_ae hs).mpr
    apply (Measure.ae_ae_comm hs).mpr
    refine ae_of_all _ fun y => ?_
    by_cases ht : t.toNNReal ≤ T
    · filter_upwards [he (⟨_,ht⟩,y)] with ω hw
      change H t.toNNReal ω y = G t.toNNReal ω y at hw
      simp [I,zeroExtendField,heatIntegrand,hw]
    · have ht' : ¬(0 < (t.toNNReal:ℝ) ∧ (t.toNNReal:ℝ) < q.1.val) :=
        fun hz => ht (le_trans (show t.toNNReal ≤ q.1.val from hz.2.le) q.1.property)
      exact ae_of_all _ fun ω => by
        simp only [Function.comp_apply,id_eq,I,zeroExtendField,heatIntegrand,delayedConvolutionKernel,convolutionKernel,
          ite_eq_right ht',ite_self,zero_mul]
  have h₁ := (heatDomain_iff_memLp hh).mp d
  have h₂ := h₁.ae_eq ha
  refine ⟨(heatDomain_iff_memLp hg).mpr h₂,?_⟩
  unfold stochasticConvolution predictableIntegral
  apply congrArg (closureIntegral W)
  apply Subtype.ext
  exact MemLp.toLp_congr h₁ h₂ ha

theorem FieldMild.transfer (h : FieldMild b σ W f T H) (hb : Measurable b)
    (hs : Measurable σ) (hh : PredictableField F H) (hg : PredictableField F G)
    (he : ∀ p : Site T, (fun ω => H p.1 ω p.2) =ᵐ[P] fun ω => G p.1 ω p.2) :
    FieldMild b σ W f T G := by
  have hi (c : Coefficient) (p : Site T) :
      (fun ω => applyField c H p.1 ω p.2) =ᵐ[P] fun ω => applyField c G p.1 ω p.2 :=
    (he p).mono fun _ hw => congrArg (fun z => c (p.1,p.2,z)) hw
  obtain ⟨hσ,hd⟩ := h
  refine ⟨predictable_apply hs hg, fun q => ?_⟩
  obtain ⟨hi',d,hu⟩ := hd q
  have eq := drift_eq (predictable_apply hb hh) (predictable_apply hb hg) (hi b) q
  obtain ⟨d',he'⟩ := convolution_eq W hσ (predictable_apply hs hg) (hi σ) q d
  refine ⟨?_,d',?_⟩
  · filter_upwards [hi',eq] with ω hw heq
    exact hw.congr heq
  filter_upwards [he q,hu,eq] with ω hw hw' hd'
  rw [← hw,hw',driftValue,driftValue,integral_congr_ae hd',he']

theorem mild_iff_field :
    Mild B S W α f U ↔ FieldMild B.f S.f W f T (rep U) := by
  constructor
  · exact fun h => ⟨S.predictable U,fun q =>
      ⟨(B.deterministic_domain U α.property.le q.1.property q.2).1,S.domain U α.property.le q.1.property q.2,h q⟩⟩
  · rintro ⟨_,h⟩ q
    exact (h q).2.choose_spec

end SheTheorem.Picard
