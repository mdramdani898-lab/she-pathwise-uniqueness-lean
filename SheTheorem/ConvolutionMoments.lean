module

public import SheTheorem.StochasticConvolution
public import SheTheorem.TemperedHeatKernel
public import SheTheorem.WeightedL1

@[expose] public section
open MeasureTheory Set
open scoped NNReal
noncomputable section
namespace SheTheorem

/-- The half-lag identity used in (26). -/
theorem heatKernel_sq_half {t : ℝ} (ht : 0 < t) (z : ℝ) :
    heatKernel t z ^ 2 = (2 * Real.sqrt (Real.pi * t))⁻¹ * heatKernel (t / 2) z := by
  have hp : 0 < t / 2 := half_pos ht
  have hn : Real.sqrt (2 * Real.pi * t) ^ 2 = 2 * Real.pi * t :=
    Real.sq_sqrt (by positivity)
  have he : -(z ^ 2) / (2 * t) + -(z ^ 2) / (2 * t) = -(z ^ 2) / (2 * (t / 2)) := by
    field_simp
    ring
  simp only [heatKernel, ite_eq_left ht, ite_eq_left hp]
  rw [mul_pow, inv_pow, hn, sq (Real.exp _), ← Real.exp_add, he,
    show 2 * Real.pi * (t / 2) = Real.pi * t by ring, ← mul_assoc, ← mul_inv,
    mul_assoc 2 (Real.sqrt _), ← sq, Real.sq_sqrt (by positivity)]
  ring

/-- Equality in (26), prior to applying the semigroup bound of Lemma 2.5. -/
theorem integral_stabilityWeight_heatKernel_sq {t : ℝ} (ht : 0 < t) (a y : ℝ) :
    (∫ x, stabilityWeight a x * heatKernel t (x - y) ^ 2) =
      (∫ x, heatKernel (t / 2) (y - x) * stabilityWeight a x) /
        (2 * Real.sqrt (Real.pi * t)) := by
  rw [div_eq_inv_mul, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [heatKernel_sq_half ht, show x - y = -(y - x) by ring, heatKernel_neg]
  ring

private theorem tilted_slice {s r : ℝ} (hs : 0 ≤ s) (x a q : ℝ) :
    Integrable (fun y => delayedConvolutionKernel s r x (q,y) ^ 2 * Real.exp (a*y)) volume ∧
    (∫ y, delayedConvolutionKernel s r x (q,y) ^ 2 * Real.exp (a*y)) ≤
      Real.exp (a*x + a^2*(r-s)/4) * ∫ y, delayedConvolutionKernel s r x (q,y) ^ 2 := by
  by_cases hq : s < q ∧ q < r
  · have hp : 0 < q ∧ q < r := ⟨hs.trans_lt hq.1, hq.2⟩
    have ht := sub_pos.mpr hq.2
    have ht' := half_pos ht
    obtain ⟨hi,he⟩ := heatKernel_exp_tilt ht' a x
    simp only [delayedConvolutionKernel, ite_eq_left hq.1, convolutionKernel, ite_eq_left hp,
      heatKernel_sq_half ht, mul_assoc]
    refine ⟨hi.const_mul _, ?_⟩
    rw [integral_const_mul, he, integral_const_mul, integral_heatKernel_sub ht', mul_one, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (sub_le_sub_left hq.1.le r) (sq_nonneg a)
    linarith
  · by_cases h : s < q
    · have hr : ¬q < r := fun hr => hq ⟨h, hr⟩
      simp [delayedConvolutionKernel, convolutionKernel, hr]
    · simp [delayedConvolutionKernel, h]

/-- Signed exponential tilts are integrated against the exact squared kernel. -/
theorem delayedConvolutionKernel_exp_tilt {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (x a : ℝ) :
    Integrable (fun p => delayedConvolutionKernel s r x p ^ 2 * Real.exp (a*p.2)) volume ∧
    (∫ p, delayedConvolutionKernel s r x p ^ 2 * Real.exp (a*p.2)) ≤
      Real.exp (a*x + a^2*(r-s)/4) * (Real.sqrt (r-s) / Real.sqrt Real.pi) := by
  let g := fun p => delayedConvolutionKernel s r x p ^ 2 * Real.exp (a*p.2)
  have hm : Measurable g := ((measurable_delayedConvolutionKernel s r x).pow_const 2).mul
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd))
  have hn (p : ℝ × ℝ) : 0 ≤ g p := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hk := integrable_sq_delayedConvolutionKernel (hs.trans hsr) s x
  have he := integral_sq_delayedConvolutionKernel hs hsr x
  rw [Measure.volume_eq_prod ℝ ℝ] at hk he ⊢
  have hb := hk.integral_prod_left.const_mul (Real.exp (a*x + a^2*(r-s)/4))
  have hi : Integrable (fun q => ∫ y, g (q,y)) volume := by
    apply hb.mono' hm.aestronglyMeasurable.integral_prod_right'
    refine ae_of_all _ fun q => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun y => hn (q,y))]
    exact (tilted_slice hs (r := r) x a q).2
  have hg : Integrable g (volume.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun q => (tilted_slice hs (r := r) x a q).1, ?_⟩
    simp only [Real.norm_of_nonneg (hn _)]
    exact hi
  refine ⟨hg, ?_⟩
  rw [integral_prod _ hg, ← he, integral_prod _ hk, ← integral_const_mul]
  exact integral_mono hi hb fun q => (tilted_slice hs (r := r) x a q).2

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ → ℝ} {s r : ℝ≥0}

/-- Exponentially growing second moments on the open integration interval are
allowed. The two signed tilts avoid any global spatial boundedness condition. -/
theorem heatDomain_of_exponential_secondMoment (h : PredictableField F B) (hsr : s ≤ r)
    (x : ℝ) {M a : ℝ} (hM : 0 ≤ M)
    (hb : ∀ q ∈ Ioo s r, ∀ y, Integrable (fun ω => B q ω y ^ 2) P ∧
      (∫ ω, B q ω y ^ 2 ∂P) ≤ M * Real.exp (a * |y|)) :
    HeatDomain P B s r x ∧
    (∫ z, heatEnergyDensity B s r x z ∂volume.prod P) ≤
      M * ((Real.exp (a*x + a^2*((r : ℝ)-s)/4) + Real.exp (-a*x + a^2*((r : ℝ)-s)/4)) *
        (Real.sqrt ((r : ℝ)-s) / Real.sqrt Real.pi)) := by
  let G (p : ℝ × ℝ) := M * (Real.exp (a*p.2) + Real.exp (-a*p.2))
  let K := delayedConvolutionKernel s r x
  have hsr' : (s : ℝ) ≤ r := hsr
  have hp := delayedConvolutionKernel_exp_tilt (show 0 ≤ (s : ℝ) from s.property) hsr' x a
  have hn := delayedConvolutionKernel_exp_tilt (show 0 ≤ (s : ℝ) from s.property) hsr' x (-a)
  have e : (fun p => K p ^ 2 * G p) = fun p => M *
      (K p ^ 2 * Real.exp (a*p.2) + K p ^ 2 * Real.exp (-a*p.2)) := by
    funext p
    unfold G
    ring
  have hi : Integrable (fun p => K p ^ 2 * G p) volume := by
    rw [e]
    exact (hp.1.add hn.1).const_mul M
  have hd : HeatDomain P B s r x ∧ (∫ z, heatEnergyDensity B s r x z ∂volume.prod P) ≤
      ∫ p, K p ^ 2 * G p := by
    apply heatDomain_of_secondMoment (M := G) h hi
    refine ae_of_all _ fun p hq => ?_
    have hq' : p.1.toNNReal ∈ Ioo s r := by
      change (s : ℝ) < (p.1.toNNReal : ℝ) ∧ (p.1.toNNReal : ℝ) < (r : ℝ)
      rw [Real.coe_toNNReal _ (s.property.trans hq.1.le)]
      exact hq
    obtain ⟨hi', hb'⟩ := hb _ hq' p.2
    refine ⟨hi', hb'.trans (mul_le_mul_of_nonneg_left ?_ hM)⟩
    rcases le_total 0 p.2 with hy|hy
    · rw [abs_of_nonneg hy]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hy, mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  refine ⟨hd.1, hd.2.trans ?_⟩
  rw [e, integral_const_mul, integral_add hp.1 hn.1, add_mul]
  have hneg := hn.2
  rw [neg_sq] at hneg
  exact mul_le_mul_of_nonneg_left (add_le_add hp.2 hneg) hM

/-- The diffusion term stopped as in Lemma 2.4. At time zero the value is
irrelevant to the integral and is set to zero by stopField. -/
def stoppedDiffusion (τ : Ω → WithTop ℝ≥0) (σ : Coefficient) (u : SolutionField Ω) :=
  stopField τ (fun q ω y => σ (q, y, u q ω y))

variable {τ : Ω → WithTop ℝ≥0} {u : SolutionField Ω} {b σ : Coefficient}

theorem PredictableField.stoppedDiffusion (hu : PredictableField F u)
    (hτ : IsStoppingTime F τ) (hσ : Measurable σ) :
    PredictableField F (SheTheorem.stoppedDiffusion τ σ u) := by
  apply PredictableField.stopField _ hτ
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : ℝ≥0 × Ω => p.1) := by
    apply measurable_of_Ioi
    intro a
    convert measurableSet_predictable_Ioi_prod (𝓕 := F) (i := a) MeasurableSet.univ using 1
    ext p
    simp
  exact hσ.comp ((ht.comp measurable_fst).prodMk (measurable_snd.prodMk hu))

/-- Spatial growth bound for the stopped diffusion, uniform in the input time. -/
theorem secondMoment_stoppedDiffusion (P : Measure Ω) [IsProbabilityMeasure P]
    (hu : PredictableField F u) (hτ : IsStoppingTime F τ)
    (hσ : Measurable σ) (hH : ConditionH b σ) (s : ℝ≥0)
    (κ : PositiveExponent) {n : ℝ} (hn : 0 ≤ n)
    (hloc : ∀ᵐ ω ∂P, ∀ q ≤ r, (q : WithTop ℝ≥0) ≤ τ ω →
      ∀ y, temWeight κ y * |u q ω y| ≤ n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ Ioo s r, ∀ y,
      Integrable (fun ω => stoppedDiffusion τ σ u q ω y ^ 2) P ∧
      (∫ ω, stoppedDiffusion τ σ u q ω y ^ 2 ∂P) ≤ M * Real.exp (2 * κ.val * |y|) := by
  obtain ⟨γ, _, hγ⟩ := hH
  obtain ⟨C, L, K, a, d, hc⟩ := hγ r
  have h := hu.stoppedDiffusion hτ hσ
  let D := (C : ℝ) * (1 + n)
  refine ⟨D ^ 2, sq_nonneg D, ?_⟩
  intro q hq y
  let E := Real.exp (κ.val * |y|)
  have he : 1 ≤ E := Real.one_le_exp_iff.mpr (mul_nonneg κ.property.le (abs_nonneg _))
  have he' : 0 < E := Real.exp_pos _
  have hb : ∀ᵐ ω ∂P, stoppedDiffusion τ σ u q ω y ^ 2 ≤
      D ^ 2 * Real.exp (2 * κ.val * |y|) := by
    filter_upwards [hloc] with ω hω
    have hsq : Real.exp (2 * κ.val * |y|) = E ^ 2 := by
      rw [mul_assoc, two_mul, Real.exp_add, sq]
    rw [hsq, ← mul_pow, ← sq_abs (stoppedDiffusion _ _ _ _ _ _)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    unfold stoppedDiffusion stopField
    split_ifs with ht
    · have hval : |u q ω y| ≤ n * E := by
        have hw := hω q hq.2.le ht.2 y
        unfold temWeight at hw
        rw [neg_mul, Real.exp_neg, inv_mul_eq_div] at hw
        exact (div_le_iff₀ he').mp hw
      have hg := hc.growth q hq.2.le y (u q ω y)
      apply le_trans ((le_add_of_nonneg_left (abs_nonneg _)).trans hg)
      unfold D
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) C.property
    · rw [abs_zero]
      unfold D
      positivity
  have hsec : Measurable (fun ω => stoppedDiffusion τ σ u q ω y) := by
    have hm : Measurable[F q] (fun ω => stoppedDiffusion τ σ u q ω y) := by
      let : MeasurableSpace Ω := F q
      exact (h.measurable_section q).comp (measurable_id.prodMk measurable_const)
    exact hm.mono (F.le q) le_rfl
  have hi : Integrable (fun ω => stoppedDiffusion τ σ u q ω y ^ 2) P :=
    (integrable_const _).mono' (hsec.pow_const 2).aestronglyMeasurable (by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hb)
  exact ⟨hi, by simpa using integral_mono_ae hi (integrable_const _) hb⟩

/-- The localized path bound and (H) give the scalar domain, without a
global second moment assumption on the solution. -/
theorem heatDomain_stoppedDiffusion (P : Measure Ω) [IsProbabilityMeasure P]
    (hu : PredictableField F u) (hτ : IsStoppingTime F τ)
    (hσ : Measurable σ) (hH : ConditionH b σ) (hsr : s ≤ r)
    (κ : PositiveExponent) {n : ℝ} (hn : 0 ≤ n)
    (hloc : ∀ᵐ ω ∂P, ∀ q ≤ r, (q : WithTop ℝ≥0) ≤ τ ω →
      ∀ y, temWeight κ y * |u q ω y| ≤ n) (x : ℝ) :
    HeatDomain P (stoppedDiffusion τ σ u) s r x := by
  obtain ⟨M,hM,hb⟩ := secondMoment_stoppedDiffusion P hu hτ hσ hH s κ hn hloc
  exact (heatDomain_of_exponential_secondMoment (hu.stoppedDiffusion hτ hσ) hsr x hM hb).1

end SheTheorem
