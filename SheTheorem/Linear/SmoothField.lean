module
public import SheTheorem.Linear.SmoothSpace
public import SheTheorem.RestartDrift

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear.Smooth
open WeightedConvolution HilbertIntegral

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {H G : SolutionField Ω}

def field (ε : ℝ≥0) (H : SolutionField Ω) : SolutionField Ω :=
  fun q ω => heatAverage (H q ω) ε

omit m in
@[simp] theorem field_zero (H : SolutionField Ω) : field 0 H = H := by
  funext t ω x
  simp [field]

theorem pred (ε : ℝ≥0) (h : PredictableField F H) : PredictableField F (field ε H) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact smooth_measurable (g := fun p : ℝ≥0 × Ω => H p.1 p.2) h ε

omit m in
theorem window (ε s t : ℝ≥0) (H : SolutionField Ω) :
    timeWindow s t (field ε H) = field ε (timeWindow s t H) := by
  funext q ω x
  by_cases h : q ∈ Ioc s t <;> simp [field,timeWindow,h,heatAverage]

abbrev base (P : Measure Ω) := (volume : Measure ℝ).prod P
abbrev Bundle (P : Measure Ω) := State (base P) 0

def row (H : SolutionField Ω) (p : ℝ × Ω) (x : ℝ) := zeroExtendField H (p.1,p.2,x)

def Reads (H : SolutionField Ω) (X : Bundle P) :=
  ∀ᵐ p ∂base P, (X p : ℝ → ℝ) =ᵐ[spatialMeasure 0] row H p

theorem read_exists (h : PredictableField F H) (hf : MemLp (zeroExtendField H) 2 (noiseMeasure P)) :
    ∃ X : Bundle P, Reads H X := by
  have hm : Measurable (Function.uncurry (row H)) :=
    h.measurable_zeroExtend.comp MeasurableEquiv.prodAssoc.measurable
  have hi : Integrable (fun z => (Function.uncurry (row H) z)^2)
      ((base P).prod (spatialMeasure 0)) := by
    rw [measure_zero]
    exact ((measurePreserving_prodAssoc (volume : Measure ℝ) P (volume : Measure ℝ)).integrable_comp_emb
      MeasurableEquiv.prodAssoc.measurableEmbedding).mpr
        ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf)
  obtain ⟨X,hX⟩ := exists_rows hm (μ := base P) (δ := spatialMeasure 0) (by
    erw [← lintegral_prod (μ := base P) (ν := spatialMeasure 0) _ (hm.pow_const 2).ennreal_ofReal.aemeasurable]
    exact (lintegral_ofReal_ne_top_iff_integrable (hm.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun _ => sq_nonneg _)).mpr hi)
  exact ⟨X,hX.agrees⟩

variable {X Y : Bundle P}

theorem Reads.mem (hx : Reads H X) (h : PredictableField F H) :
    MemLp (zeroExtendField H) 2 (noiseMeasure P) := by
  have hm : Measurable (Function.uncurry (row H)) :=
    h.measurable_zeroExtend.comp MeasurableEquiv.prodAssoc.measurable
  have hi := (rows_of_agrees hm hx).square
  rw [measure_zero] at hi
  rw [memLp_two_iff_integrable_sq h.measurable_zeroExtend.aestronglyMeasurable]
  exact ((measurePreserving_prodAssoc (volume : Measure ℝ) P (volume : Measure ℝ)).integrable_comp_emb
    MeasurableEquiv.prodAssoc.measurableEmbedding).mp
      ((memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi)

theorem Reads.norm (hx : Reads H X) (hf : MemLp (zeroExtendField H) 2 (noiseMeasure P)) :
    ‖hf.toLp _‖ = ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have he : ‖hf.toLp _‖^2 = ∫ z, (zeroExtendField H z)^2 ∂noiseMeasure P := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with z hz
    simp [hz,sq]
  let mp := measurePreserving_prodAssoc (volume : Measure ℝ) P (volume : Measure ℝ)
  have hi := (mp.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr
    ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf)
  erw [he,← mp.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding,integral_prod _ hi,
    ← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx] with p hp
  rw [L2.inner_def]
  rw [← measure_zero]
  apply integral_congr_ae
  filter_upwards [hp] with x hx'
  rw [Real.inner_apply,hx',Function.comp_apply,sq]
  rfl

omit [IsProbabilityMeasure P] in
theorem Reads.sub (hx : Reads H X) (hy : Reads G Y) : Reads (H-G) (X-Y) := by
  filter_upwards [hx,hy,Lp.coeFn_sub X Y] with p h k e
  rw [e,Pi.sub_apply]
  filter_upwards [h,k,Lp.coeFn_sub (X p) (Y p)] with x h' k' e'
  simp only [e',Pi.sub_apply,h',k',row,zeroExtendField]
  split <;> simp

abbrev act (P : Measure Ω) (ε : ℝ≥0) := evolve (base P) (a := 0) le_rfl ε

omit [IsProbabilityMeasure P] in
theorem Reads.act (hx : Reads H X) (ε : ℝ≥0) : Reads (field ε H) (Smooth.act P ε X) := by
  filter_upwards [hx,(op ε).coeFn_compLpL X] with p hp he
  change Smooth.act P ε X p = _ at he
  rw [he]
  refine (heatOp_row (a := 0) le_rfl ε.property _ hp).trans ?_
  filter_upwards [] with x
  by_cases h : 0 ≤ p.1 <;> simp [field,row,zeroExtendField,h,heatAverage]

theorem mem (ε : ℝ≥0) (h : PredictableField F H) (hf : MemLp (zeroExtendField H) 2 (noiseMeasure P)) :
    MemLp (zeroExtendField (field ε H)) 2 (noiseMeasure P) := by
  obtain ⟨X,hx⟩ := read_exists h hf
  exact (hx.act ε).mem (pred ε h)

omit [IsProbabilityMeasure P] in
theorem act_contract (ε : ℝ≥0) (X : Bundle P) : ‖act P ε X‖ ≤ ‖X‖ := by
  have h : ‖op ε‖ ≤ 1 := (op ε).opNorm_le_bound zero_le_one (by simpa using contract ε)
  exact ((op ε).norm_compLp_le X).trans (mul_le_of_le_one_left (norm_nonneg _) h)


omit [IsProbabilityMeasure P] in
theorem act_limit (X : Bundle P) : Tendsto (fun ε => act P ε X) (𝓝 0) (𝓝 X) := by
  have h : Tendsto (fun ε : ℝ≥0 => ∫ p, ‖op ε (X p) - X p‖ ^ 2 ∂base P)
      (𝓝 0) (𝓝 0) := by
    convert tendsto_integral_filter_of_dominated_convergence (μ := base P)
      (f := fun _ => (0 : ℝ)) (l := 𝓝 (0 : ℝ≥0))
      (F := fun ε p => ‖op ε (X p) - X p‖ ^ 2)
      (fun p => 4 * ‖X p‖ ^ 2) ?_ ?_
      (((memLp_two_iff_integrable_sq_norm (Lp.memLp X).aestronglyMeasurable).mp
        (Lp.memLp X)).const_mul 4) ?_ using 1 <;> try simp
    · filter_upwards [] with ε
      exact ((((op ε).continuous.comp_stronglyMeasurable
        (Lp.stronglyMeasurable X)).sub (Lp.stronglyMeasurable X)).norm.pow 2).aestronglyMeasurable
    · filter_upwards [] with ε
      filter_upwards [] with p
      have he : ‖op ε (X p) - X p‖ ≤ 2 * ‖X p‖ :=
        (norm_sub_le _ _).trans (by linarith [contract ε (X p)])
      exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq (by ring)
    · filter_upwards [] with p
      simpa using (((op_limit (X p)).sub_const (X p)).norm.pow 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs := h.sqrt
  rw [Real.sqrt_zero] at hs
  apply hs.congr
  intro ε
  have he : ‖act P ε X - X‖^2 = ∫ p, ‖op ε (X p) - X p‖ ^ 2 ∂base P := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (act P ε X) X,(op ε).coeFn_compLpL X] with p hp hu
    change act P ε X p = op ε (X p) at hu
    rw [hp,Pi.sub_apply,hu,real_inner_self_eq_norm_sq]
  exact (congrArg Real.sqrt he.symm).trans (Real.sqrt_sq (norm_nonneg _))

end SheTheorem.Linear.Smooth
