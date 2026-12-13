module
public import SheTheorem.WeakExistence.PicardTranslation
public import SheTheorem.GridMartingale

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {μ : ℝ}
    (A : Source T) (U : space P F 2 T 0 μ) (W : WhiteNoise P F) (hμ : 0 ≤ μ)

def Source.Y (q : Site T) := A.noise U W hμ q.1.property q.2

theorem Source.adapted_Y (q : Site T) : AEStronglyMeasurable[F q.1.val] (A.Y U W hμ q) P := by
  let h := (A.predictable U).heatIntegrand 0 q.1.val q.2
  let hf := (heatDomain_iff_memLp (A.predictable U)).mp (A.domain U hμ q.1.property q.2)
  have he : timeWindow 0 q.1.val (heatIntegrand (A.field U) 0 q.1.val q.2) =
      heatIntegrand (A.field U) 0 q.1.val q.2 := by
    funext t ω y
    by_cases ht : t ∈ Ioc 0 q.1.val
    · simp [timeWindow,ht]
    · have hn : ¬ (0 < t ∧ t < q.1.val) := fun hh => ht ⟨hh.1,hh.2.le⟩
      simp [timeWindow,ht,heatIntegrand,delayedConvolutionKernel,convolutionKernel,hn]
  have he' : integralUpTo W h hf q.1.val = A.Y U W hμ q := by
    unfold integralUpTo Y noise stochasticConvolution predictableIntegral
    apply congrArg (closureIntegral W)
    apply Subtype.ext
    apply MemLp.toLp_congr (timeWindow_memLp hf 0 q.1.val) hf
    rw [he]
  rw [← he']
  exact integralUpTo_aestronglyMeasurable W h hf _

private def orderEquiv : Plane × Ω ≃ᵐ ℝ × Ω × ℝ :=
  MeasurableEquiv.prodAssoc.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.prodComm)

private theorem order_mp (P : Measure Ω) [SFinite P] :
    MeasurePreserving orderEquiv (volume.prod P) (volume.prod (P.prod volume)) := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod Measure.measurePreserving_swap).comp
    (measurePreserving_prodAssoc volume volume P)

def diffEnergy (H : SolutionField Ω) (q p : Site T) (z : Plane × Ω) :=
  ((K q z.1 - K p z.1) * H z.1.1.toNNReal z.2 z.1.2)^2

theorem sq_integral {α : Type*} {ma : MeasurableSpace α} {ν : Measure α} (v : Lp ℝ 2 ν) :
    Integrable (fun z => v z ^ 2) ν ∧ (∫ z, v z ^ 2 ∂ν) = ‖v‖^2 := by
  refine ⟨(memLp_two_iff_integrable_sq (Lp.memLp v).aestronglyMeasurable).mp (Lp.memLp v),?_⟩
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [sq]

theorem Source.diffEnergy_eq (q p : Site T) :
    Integrable (diffEnergy (A.field U) q p) (volume.prod P) ∧
    (∫ z, diffEnergy (A.field U) q p z ∂volume.prod P) =
      ‖A.Y U W hμ q - A.Y U W hμ p‖^2 := by
  let hf (v : Site T) := (heatDomain_iff_memLp (A.predictable U)).mp
    (A.domain U hμ v.1.property v.2)
  let V (v : Site T) := (hf v).toLp _
  have hn : ‖A.Y U W hμ q - A.Y U W hμ p‖ = ‖V q - V p‖ := by
    unfold Y noise stochasticConvolution predictableIntegral
    rw [← map_sub, LinearIsometry.norm_map]
    rfl
  let g (z : ℝ × Ω × ℝ) := (V q - V p) z ^ 2
  have he : g ∘ orderEquiv =ᵐ[volume.prod P] diffEnergy (A.field U) q p := by
    have mp := (order_mp P).quasiMeasurePreserving
    filter_upwards [mp.ae (Lp.coeFn_sub (V q) (V p)), mp.ae (hf q).coeFn_toLp,
      mp.ae (hf p).coeFn_toLp] with z hz hq hp
    simp only [Function.comp_apply, g, hz, Pi.sub_apply, V, hq, hp]
    rcases z with ⟨⟨s,y⟩,ω⟩
    change (zeroExtendField _ (s,ω,y) - zeroExtendField _ (s,ω,y))^2 = _
    by_cases hs : 0 ≤ s
    · simp [zeroExtendField,hs,heatIntegrand,diffEnergy,K,sub_mul]
    · simp [zeroExtendField,hs,diffEnergy,K,delayedConvolutionKernel,
        not_lt.mpr (not_le.mp hs).le]
  rw [hn]
  exact ⟨((order_mp P).integrable_comp_emb orderEquiv.measurableEmbedding |>.mpr
    (sq_integral (V q - V p)).1).congr he, (integral_congr_ae he.symm).trans
      (((order_mp P).integral_comp orderEquiv.measurableEmbedding g).trans
        (sq_integral (V q - V p)).2)⟩

theorem K_vanish (q : Site T) (z : Plane) (hz : ¬ (0 < z.1 ∧ z.1 < (T:ℝ))) : K q z = 0 := by
  have hn : ¬ (0 < z.1 ∧ z.1 < (q.1.val:ℝ)) :=
    fun h => hz ⟨h.1, h.2.trans_le q.1.property⟩
  simp only [K,delayedConvolutionKernel,convolutionKernel,ite_eq_right hn,ite_self]

theorem shifted_diff_sq (a : ℝ) (q p : Site T) :
    ∀ᵐ z ∂(volume : Measure Plane), 0 < z.1 →
      (shifted a q - shifted a p) z ^ 2 =
        (K q z - K p z)^2 * Real.exp (2*a*z.2) := by
  filter_upwards [shifted_ae a q, shifted_ae a p,
    Lp.coeFn_sub (shifted a q) (shifted a p)] with z hq hp he hz
  rw [he,Pi.sub_apply,hq hz,hp hz,← sub_mul,mul_pow,sq (Real.exp _),← Real.exp_add,
    mul_assoc 2,two_mul]

def Source.D : ℝ := 2 * (A.C : ℝ)^2 * (4 + ‖U‖^2)

omit [IsProbabilityMeasure P] in
theorem Source.D_nonneg : 0 ≤ A.D U := by unfold D; positivity

theorem Source.Y_difference (q p : Site T) :
    ‖A.Y U W hμ q - A.Y U W hμ p‖^2 ≤
      A.D U * (‖shifted μ q - shifted μ p‖^2 + ‖shifted (-μ) q - shifted (-μ) p‖^2) := by
  obtain ⟨hi,he⟩ := A.diffEnergy_eq U W hμ q p
  let f := shifted μ q - shifted μ p
  let g := shifted (-μ) q - shifted (-μ) p
  obtain ⟨hf,ef⟩ := sq_integral f
  obtain ⟨hg,eg⟩ := sq_integral g
  change _ ≤ A.D U * (‖f‖^2 + ‖g‖^2)
  rw [← he, integral_prod _ hi, ← ef, ← eg, ← integral_add hf hg, ← integral_const_mul]
  apply integral_mono_ae hi.integral_prod_left ((hf.add hg).const_mul _)
  filter_upwards [shifted_diff_sq μ q p, shifted_diff_sq (-μ) q p] with z hp hn
  change (∫ ω, ((K q z - K p z) * A.field U z.1.toNNReal ω z.2)^2 ∂P) ≤
    A.D U * (f z^2 + g z^2)
  by_cases hz : 0 < z.1 ∧ z.1 < (T:ℝ)
  · have ht : z.1.toNNReal ≤ T := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hz.1.le]
      exact hz.2.le
    simp only [mul_pow,integral_const_mul]
    have h := mul_le_mul_of_nonneg_left (A.envelope U hμ _ ht z.2).2 (sq_nonneg (K q z - K p z))
    refine h.trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (A.D_nonneg U)
    rcases le_total 0 z.2 with hy|hy
    · rw [abs_of_nonneg hy, ← hp hz.1]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [abs_of_nonpos hy, show 2*μ*(-z.2) = 2*(-μ)*z.2 by ring, ← hn hz.1]
      exact le_add_of_nonneg_left (sq_nonneg _)
  · simp only [K_vanish _ z hz,sub_self,zero_mul,zero_pow (by decide : 2 ≠ 0),integral_zero]
    exact mul_nonneg (A.D_nonneg U) (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem Source.continuous_Y : Continuous (A.Y U W hμ) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  let b (q : Site T) := A.D U *
    (‖shifted μ q - shifted μ p‖^2 + ‖shifted (-μ) q - shifted (-μ) p‖^2)
  have hc : Continuous b := continuous_const.mul
    ((((continuous_shifted μ).sub continuous_const).norm.pow 2).add
      (((continuous_shifted (-μ)).sub continuous_const).norm.pow 2))
  apply squeeze_zero (fun _ => dist_nonneg) (g := fun q => Real.sqrt (b q))
  · intro q
    rw [dist_eq_norm]
    exact Real.le_sqrt_of_sq_le (A.Y_difference U W hμ q p)
  · simpa [b] using hc.sqrt.tendsto p

theorem Source.predictable_Y :
    ∃ H : SolutionField Ω, PredictableField F H ∧
      ∀ q : Site T, (fun ω => H q.1 ω q.2) =ᵐ[P] (A.Y U W hμ q : Ω → ℝ) :=
  finite_predictable_version _ (A.continuous_Y U W hμ) (A.adapted_Y U W hμ)

end SheTheorem.Picard
