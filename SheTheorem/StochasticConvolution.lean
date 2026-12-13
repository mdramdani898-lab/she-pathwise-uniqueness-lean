module

public import SheTheorem.PredictableIntegral
public import SheTheorem.ConvolutionEnergy

@[expose] public section
open MeasureTheory Set
open scoped NNReal
noncomputable section
namespace SheTheorem

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
variable {B : ℝ≥0 → Ω → ℝ → ℝ} {s r : ℝ≥0} {x : ℝ}

/-- Integrand of the scalar convolution. Both time endpoints are set to zero. -/
def heatIntegrand (B : ℝ≥0 → Ω → ℝ → ℝ) (s r : ℝ≥0) (x : ℝ)
    (q : ℝ≥0) (ω : Ω) (y : ℝ) : ℝ :=
  delayedConvolutionKernel s r x (q, y) * B q ω y

theorem PredictableField.heatIntegrand (h : PredictableField F B) (s r : ℝ≥0) (x : ℝ) :
    PredictableField F (SheTheorem.heatIntegrand B s r x) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : ℝ≥0 × Ω => p.1) := by
    apply measurable_of_Ioi
    intro a
    convert measurableSet_predictable_Ioi_prod (𝓕 := F) (i := a) MeasurableSet.univ using 1
    ext p
    simp
  exact ((measurable_delayedConvolutionKernel s r x).comp
    ((measurable_coe_nnreal_real.comp (ht.comp measurable_fst)).prodMk measurable_snd)).mul h

/-- Square density in space-time then sample order. -/
def heatEnergyDensity (B : ℝ≥0 → Ω → ℝ → ℝ) (s r : ℝ≥0) (x : ℝ)
    (z : (ℝ × ℝ) × Ω) : ℝ :=
  (delayedConvolutionKernel s r x z.1 * B z.1.1.toNNReal z.2 z.1.2) ^ 2

/-- Finiteness of the scalar mean-square domain at one observation point.
Using integrability avoids assigning a finite energy to a divergent integral. -/
def HeatDomain (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ → ℝ) (s r : ℝ≥0) (x : ℝ) : Prop :=
  Integrable (heatEnergyDensity B s r x) (volume.prod P)

private def fieldOrder : (ℝ × ℝ) × Ω ≃ᵐ ℝ × Ω × ℝ :=
  MeasurableEquiv.prodAssoc.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.prodComm)

private theorem fieldOrder_preserving (P : Measure Ω) [SFinite P] :
    MeasurePreserving fieldOrder (volume.prod P) (volume.prod (P.prod volume)) := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod Measure.measurePreserving_swap).comp
    (measurePreserving_prodAssoc volume volume P)

private theorem heatEnergyDensity_eq (B : ℝ≥0 → Ω → ℝ → ℝ) (s r : ℝ≥0) (x : ℝ) :
    heatEnergyDensity B s r x =
      (fun p => zeroExtendField (heatIntegrand B s r x) p ^ 2) ∘ fieldOrder := by
  funext z
  rcases z with ⟨⟨q,y⟩,ω⟩
  change _ = zeroExtendField (heatIntegrand B s r x) (q,ω,y) ^ 2
  by_cases hq : 0 ≤ q
  · simp [heatEnergyDensity, zeroExtendField, heatIntegrand, hq]
  · have hn : ¬(s : ℝ) < q := not_lt.mpr ((not_le.mp hq).le.trans s.property)
    simp [heatEnergyDensity, zeroExtendField, delayedConvolutionKernel, hn, hq]

theorem PredictableField.measurable_heatEnergyDensity (h : PredictableField F B)
    (s r : ℝ≥0) (x : ℝ) : Measurable (heatEnergyDensity B s r x) := by
  rw [heatEnergyDensity_eq]
  exact ((h.heatIntegrand s r x).measurable_zeroExtend.pow_const 2).comp fieldOrder.measurable

theorem heatDomain_iff_memLp [SFinite P] (h : PredictableField F B) :
    HeatDomain P B s r x ↔
    MemLp (zeroExtendField (heatIntegrand B s r x)) 2 (volume.prod (P.prod volume)) := by
  rw [memLp_two_iff_integrable_sq (h.heatIntegrand s r x).measurable_zeroExtend.aestronglyMeasurable,
    HeatDomain, heatEnergyDensity_eq]
  exact (fieldOrder_preserving P).integrable_comp_emb fieldOrder.measurableEmbedding

variable [IsProbabilityMeasure P]

/-- The manuscript's scalar W_{s,r}(B)(x), an equivalence class in L²(P). -/
def stochasticConvolution (W : WhiteNoise P F) (h : PredictableField F B)
    (hd : HeatDomain P B s r x) : Lp ℝ 2 P :=
  predictableIntegral W (h.heatIntegrand s r x) ((heatDomain_iff_memLp h).mp hd)

theorem norm_sq_stochasticConvolution (W : WhiteNoise P F) (h : PredictableField F B)
    (hd : HeatDomain P B s r x) :
    ‖stochasticConvolution W h hd‖ ^ 2 = ∫ z, heatEnergyDensity B s r x z ∂volume.prod P := by
  let hf := (heatDomain_iff_memLp h).mp hd
  rw [stochasticConvolution, norm_predictableIntegral, ← real_inner_self_eq_norm_sq, L2.inner_def,
    heatEnergyDensity_eq, Function.comp_def,
    (fieldOrder_preserving P).integral_comp fieldOrder.measurableEmbedding
      (fun p => zeroExtendField (heatIntegrand B s r x) p ^ 2)]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with z hz
  simp [hz, sq]

theorem stochasticConvolution_isometry (W : WhiteNoise P F) (h : PredictableField F B)
    (hd : HeatDomain P B s r x) :
    (∫ ω, (stochasticConvolution W h hd) ω ^ 2 ∂P) =
      ∫ ω, ∫ p : ℝ × ℝ, (delayedConvolutionKernel s r x p *
        B p.1.toNNReal ω p.2) ^ 2 ∂volume ∂P := by
  refine Eq.trans ?_ (integral_prod_symm _ (show Integrable _ _ from
    (show Integrable (heatEnergyDensity B s r x) (volume.prod P) from hd)))
  rw [← norm_sq_stochasticConvolution W h hd, ← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [sq]

/-- A deterministic integrable envelope of the pointwise second moments after
multiplication by the squared kernel suffices. No moments outside (s,r) are used. -/
theorem heatDomain_of_majorant (h : PredictableField F B) {G : ℝ × ℝ → ℝ}
    (hG : Integrable G volume)
    (hb : ∀ᵐ p : ℝ × ℝ ∂volume, Integrable (fun ω => heatEnergyDensity B s r x (p,ω)) P ∧
      (∫ ω, heatEnergyDensity B s r x (p,ω) ∂P) ≤ G p) :
    HeatDomain P B s r x ∧
      (∫ z, heatEnergyDensity B s r x z ∂volume.prod P) ≤ ∫ p, G p := by
  have hm := h.measurable_heatEnergyDensity s r x
  have hn (z : (ℝ × ℝ) × Ω) : 0 ≤ heatEnergyDensity B s r x z := sq_nonneg _
  have hi : Integrable (fun p => ∫ ω, heatEnergyDensity B s r x (p,ω) ∂P) volume := by
    apply hG.mono' (hm.aestronglyMeasurable.integral_prod_right')
    filter_upwards [hb] with p hp
    rw [Real.norm_of_nonneg (integral_nonneg fun ω => hn (p,ω))]
    exact hp.2
  have hd : Integrable (heatEnergyDensity B s r x) (volume.prod P) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨hb.mono fun _ hp => hp.1, ?_⟩
    simp only [Real.norm_of_nonneg (hn _)]
    exact hi
  refine ⟨hd, ?_⟩
  rw [integral_prod _ hd]
  exact integral_mono_ae hi hG (hb.mono fun _ hp => hp.2)

/-- Only the second moment on the requested time interval is bounded.
The bound may vary in both space and time. -/
theorem heatDomain_of_secondMoment (h : PredictableField F B) {M : ℝ × ℝ → ℝ}
    (hi : Integrable (fun p => delayedConvolutionKernel s r x p ^ 2 * M p) volume)
    (hb : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ∈ Ioo (s : ℝ) (r : ℝ) →
      Integrable (fun ω => B p.1.toNNReal ω p.2 ^ 2) P ∧
        (∫ ω, B p.1.toNNReal ω p.2 ^ 2 ∂P) ≤ M p) :
    HeatDomain P B s r x ∧ (∫ z, heatEnergyDensity B s r x z ∂volume.prod P) ≤
      ∫ p, delayedConvolutionKernel s r x p ^ 2 * M p := by
  apply heatDomain_of_majorant h hi
  filter_upwards [hb] with p hp
  simp only [heatEnergyDensity, mul_pow]
  by_cases hq : p.1 ∈ Ioo (s : ℝ) (r : ℝ)
  · rw [integral_const_mul]
    exact ⟨(hp hq).1.const_mul _, mul_le_mul_of_nonneg_left (hp hq).2 (sq_nonneg _)⟩
  · have hz : delayedConvolutionKernel s r x p = 0 := by
      by_cases ha : (s : ℝ) < p.1
      · have hr : ¬p.1 < (r : ℝ) := fun hr => hq ⟨ha,hr⟩
        simp [delayedConvolutionKernel, convolutionKernel, hr]
      · simp [delayedConvolutionKernel, ha]
    simp [hz]

theorem heatDomain_of_uniform_secondMoment (h : PredictableField F B) (hsr : s ≤ r)
    (x : ℝ) {M : ℝ}
    (hb : ∀ q ∈ Ioo s r, ∀ y, Integrable (fun ω => B q ω y ^ 2) P ∧
      (∫ ω, B q ω y ^ 2 ∂P) ≤ M) :
    HeatDomain P B s r x ∧ (∫ z, heatEnergyDensity B s r x z ∂volume.prod P) ≤
      Real.sqrt ((r : ℝ) - s) / Real.sqrt Real.pi * M := by
  have hi := (integrable_sq_delayedConvolutionKernel r.property s x).mul_const M
  have hd := heatDomain_of_secondMoment (s := s) (r := r) (P := P) (M := fun _ => M) h hi
    (ae_of_all _ fun p hp => hb p.1.toNNReal (by
      have hq := s.property.trans hp.1.le
      change (s : ℝ) < (p.1.toNNReal : ℝ) ∧ (p.1.toNNReal : ℝ) < (r : ℝ)
      rw [Real.coe_toNNReal _ hq]
      exact hp) p.2)
  rw [integral_mul_const] at hd
  exact ⟨hd.1, hd.2.trans_eq (congrArg (· * M)
    (integral_sq_delayedConvolutionKernel s.property (show (s : ℝ) ≤ (r : ℝ) from hsr) x))⟩

theorem norm_sq_stochasticConvolution_le (W : WhiteNoise P F) (h : PredictableField F B)
    (hd : HeatDomain P B s r x) (hsr : s ≤ r) {M : ℝ}
    (hb : ∀ q ∈ Ioo s r, ∀ y, Integrable (fun ω => B q ω y ^ 2) P ∧
      (∫ ω, B q ω y ^ 2 ∂P) ≤ M) :
    ‖stochasticConvolution W h hd‖ ^ 2 ≤ Real.sqrt ((r : ℝ) - s) / Real.sqrt Real.pi * M := by
  rw [norm_sq_stochasticConvolution]
  exact (heatDomain_of_uniform_secondMoment h hsr x hb).2

theorem heatDomain_self (P : Measure Ω) [IsProbabilityMeasure P] (h : PredictableField F B)
    (s : ℝ≥0) (x : ℝ) : HeatDomain P B s s x :=
  (heatDomain_of_uniform_secondMoment (P := P) (M := 0) h le_rfl x
    (fun _ hq => False.elim ((lt_irrefl _) (hq.1.trans hq.2)))).1

theorem stochasticConvolution_self (W : WhiteNoise P F) (h : PredictableField F B)
    (hd : HeatDomain P B s s x) : stochasticConvolution W h hd = 0 := by
  have he := norm_sq_stochasticConvolution_le (M := 0) W h hd le_rfl
    (fun _ hq => False.elim ((lt_irrefl _) (hq.1.trans hq.2)))
  rw [mul_zero] at he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _)))

/-- The fixed-point isometry with the time window and spatial integral explicit. -/
theorem stochasticConvolution_isometry_Ioo (W : WhiteNoise P F) (h : PredictableField F B)
    (hd : HeatDomain P B s r x) :
    (∫ ω, (stochasticConvolution W h hd) ω ^ 2 ∂P) =
      ∫ ω, ∫ q in Ioo (s : ℝ) (r : ℝ), ∫ y,
        heatKernel ((r : ℝ) - q) (x - y) ^ 2 * B q.toNNReal ω y ^ 2 ∂volume ∂volume ∂P := by
  rw [stochasticConvolution_isometry]
  apply integral_congr_ae
  have hi : Integrable (heatEnergyDensity B s r x) (volume.prod P) := hd
  filter_upwards [hi.prod_left_ae] with ω hω
  change (∫ p, heatEnergyDensity B s r x (p,ω)) = _
  rw [Measure.volume_eq_prod ℝ ℝ] at hω ⊢
  rw [integral_prod _ hω, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  by_cases hq : q ∈ Ioo (s : ℝ) (r : ℝ)
  · have hp : 0 < q ∧ q < (r : ℝ) := ⟨s.property.trans_lt hq.1, hq.2⟩
    simp only [indicator_of_mem hq, heatEnergyDensity, delayedConvolutionKernel,
      ite_eq_left hq.1, convolutionKernel, ite_eq_left hp, mul_pow]
  · have hn : ∀ y, delayedConvolutionKernel s r x (q,y) = 0 := by
      intro y
      by_cases ha : (s : ℝ) < q
      · have hr : ¬q < (r : ℝ) := fun hr => hq ⟨ha,hr⟩
        simp [delayedConvolutionKernel, convolutionKernel, hr]
      · simp [delayedConvolutionKernel, ha]
    simp [indicator_of_notMem hq, heatEnergyDensity, hn]

end SheTheorem
