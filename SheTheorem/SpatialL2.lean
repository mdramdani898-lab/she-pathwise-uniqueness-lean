module

public import SheTheorem.ConvolutionRepresentative

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.WeightedConvolution
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure ℝ} [SFinite ν]

omit [SFinite ν] in
theorem norm_toLp_sq {f : ℝ → ℝ} (hf : MemLp f 2 ν) :
    ‖hf.toLp _‖^2 = ∫ x, f x^2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp [hx,sq]

/-- Realize a jointly measurable square-integrable field as a random variable
in the spatial L² space, with the exact iterated norm. -/
theorem spatialL2 {f : Ω → ℝ → ℝ} (hm : Measurable (Function.uncurry f))
    (hi : (∫⁻ ω, ∫⁻ x, ENNReal.ofReal (f ω x ^ 2) ∂ν ∂P) ≠ ∞) :
    ∃ Y : Ω → Lp ℝ 2 ν, MemLp Y 2 P ∧
      (∀ᵐ ω ∂P, (Y ω : ℝ → ℝ) =ᵐ[ν] f ω) ∧
      ENNReal.ofReal (∫ ω, ‖Y ω‖^2 ∂P) = ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (f ω x ^ 2) ∂ν ∂P := by
  classical
  let : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let e (ω : Ω) := ∫⁻ x, ENNReal.ofReal (f ω x ^ 2) ∂ν
  have he : Measurable e := (hm.pow_const 2).ennreal_ofReal.lintegral_prod_right'
  let A := {ω | e ω < ∞}
  have hA : MeasurableSet A := measurableSet_lt he measurable_const
  have hae : ∀ᵐ ω ∂P, ω ∈ A := ae_lt_top he hi
  have hf (ω : Ω) (h : ω ∈ A) : MemLp (f ω) 2 ν := by
    have h₁ : Measurable (f ω) := hm.comp (measurable_const.prodMk measurable_id)
    rw [memLp_two_iff_integrable_sq h₁.aestronglyMeasurable]
    exact (lintegral_ofReal_ne_top_iff_integrable (h₁.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _)).mp (ne_of_lt h)
  let Y (ω : Ω) := if hw : ω ∈ A then (hf ω hw).toLp _ else 0
  have hy (ω : Ω) (hw : ω ∈ A) : (Y ω : ℝ → ℝ) =ᵐ[ν] f ω := by
    simpa only [Y,dite_eq_left hw] using (hf ω hw).coeFn_toLp
  have hd (v : Lp ℝ 2 ν) : Measurable (fun ω => dist (Y ω) v) := by
    have hg : Measurable (fun z : Ω × ℝ => (f z.1 z.2 - v z.2)^2) :=
      (hm.sub ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)).pow_const 2
    have hdist : (fun ω => dist (Y ω) v) = fun ω =>
        if ω ∈ A then Real.sqrt (∫ x, (f ω x - v x)^2 ∂ν) else dist 0 v := by
      funext ω
      by_cases hw : ω ∈ A
      · rw [ite_eq_left hw,dist_eq_norm]
        have hs : (∫ x, (f ω x - v x)^2 ∂ν) = ‖Y ω - v‖^2 := by
          rw [← real_inner_self_eq_norm_sq,L2.inner_def]
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_sub (Y ω) v,hy ω hw] with x hx hz
          rw [hx,Pi.sub_apply,hz]
          simp [sq]
        rw [hs,Real.sqrt_sq (norm_nonneg _)]
      · simp [Y,hw]
    rw [hdist]
    exact Measurable.ite hA (Real.continuous_sqrt.measurable.comp
      (hg.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable) measurable_const
  have hY : AEStronglyMeasurable Y P := by
    let Z := TopologicalSpace.denseSeq (Lp ℝ 2 ν)
    have hc (n : ℕ) (ω : Ω) : ∃ i, dist (Y ω) (Z i) < (1/2 : ℝ)^n :=
      (TopologicalSpace.denseRange_denseSeq _).exists_dist_lt (Y ω) (by positivity)
    let k (n : ℕ) (ω : Ω) := Nat.find (hc n ω)
    have hk (n : ℕ) : Measurable (k n) :=
      measurable_find (hc n) fun i => measurableSet_lt (hd (Z i)) measurable_const
    apply aestronglyMeasurable_of_tendsto_ae (f := fun n => Z ∘ k n) atTop
      (fun n => (StronglyMeasurable.of_discrete.comp_measurable (hk n)).aestronglyMeasurable)
    filter_upwards [] with ω
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm _ _).trans_le (Nat.find_spec (hc n ω)).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  have heq : (∫⁻ ω, ENNReal.ofReal (‖Y ω‖^2) ∂P) = ∫⁻ ω, e ω ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hae] with ω hw
    simp only [Y,dite_eq_left hw,norm_toLp_sq]
    exact ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq (hf ω hw).aestronglyMeasurable).mp (hf ω hw))
      (Eventually.of_forall fun _ => sq_nonneg _)
  have hn : Integrable (fun ω => ‖Y ω‖^2) P :=
    (lintegral_ofReal_ne_top_iff_integrable (hY.norm.pow 2)
      (Eventually.of_forall fun _ => sq_nonneg _)).mp (heq ▸ hi)
  exact ⟨Y,(memLp_two_iff_integrable_sq_norm hY).mpr hn,hae.mono hy,
    (ofReal_integral_eq_lintegral_ofReal hn (Eventually.of_forall fun _ => sq_nonneg _)).trans heq⟩

end SheTheorem.WeightedConvolution
