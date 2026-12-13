module
public import SheTheorem.Linear.SmoothError
public import SheTheorem.Linear.SmoothIdentity
public import SheTheorem.Linear.SmoothFatou
public import SheTheorem.Linear.Auxiliary

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear
open WeightedConvolution
namespace Smooth

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a : ℝ} (W : WhiteNoise P F) (D : Data P F s t a)

/-- Equation (27), in the weighted Hilbert norm on the original space.
The limit is to the existing white-noise solution for these very data. -/
theorem solution_limit (hr : r ∈ Icc s t) :
    Tendsto (fun ε => (solution W ε D).state r) (𝓝 0)
      (𝓝 ((Linear.solution W D).state r)) := by
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro δ hδ
  let υ := D.rate + 1
  have hυ : D.rate < υ := lt_add_one _
  have h0 := D.rate_nonneg.trans hυ.le
  let u (n : ℕ) (i : Icc s t) :=
    ENNReal.ofReal (discount υ s i.val * ‖(gap W (δ n) D).state i.val‖^2)
  obtain ⟨B,_,hB⟩ := error_bound W D
  have hb (n) (i : Icc s t) : u n i ≤ ENNReal.ofReal (B^2) :=
    ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_left (sq_nonneg _) (discount_le h0 i.property.1)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hB _ _ i.property) 2))
  have hl : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 0) := by
    apply reverse_fatou _ ENNReal.ofReal_ne_top hb
    intro i
    let j (q : ℝ) : Icc s t := if hq : q.toNNReal ∈ Icc s t then ⟨_,hq⟩ else i
    refine ⟨volume.restrict (Ioo (s:ℝ) (i.val:ℝ)),kernel D υ i.val,j,
      fun n => density W (δ n) D υ i.val,
      fun n => ENNReal.ofReal (discount υ s i.val * (2 * B * residue W (δ n) D i.property)),
      mass D hυ i.property.1,fun _ => ENNReal.ofReal_ne_top,
      fun _ => measurable_density _ _ _ _ _,?_,?_,
      fun n => recursion W (δ n) D υ i.property (hB _ _ i.property)⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
      intro n
      have hm := Ioc_subset_Icc_self (of_lag i.property.2 hq)
      simp only [density_eq W _ D υ i.property.2 hq,u,j,dite_eq_left hm]
    · have he := (residue_limit W D i.property).comp hδ
      simpa [Function.comp_def] using ENNReal.tendsto_ofReal
        ((he.const_mul (2*B)).const_mul (discount υ s i.val))
  have ht := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ∞)).comp (hl ⟨r,hr⟩)
  have hp := discount_pos υ s r
  simp only [Function.comp_def,u,ENNReal.toReal_ofReal (mul_nonneg hp.le (sq_nonneg _)),
    ENNReal.toReal_zero] at ht
  have hn := (ht.div_const (discount υ s r)).sqrt
  simp only [mul_div_cancel_left₀ _ hp.ne',zero_div,Real.sqrt_zero,
    Real.sqrt_sq (norm_nonneg _)] at hn
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn

theorem mean_square_limit (hr : r ∈ Icc s t) :
    Tendsto (fun ε => ‖(solution W ε D).state r - (Linear.solution W D).state r‖^2)
      (𝓝 0) (𝓝 0) := by
  simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (solution_limit W D hr)).pow 2

/-- Equation (5) as an elementary M-integral identity for the actual solution.
At the excluded left endpoint the state is exactly D.initial by solution_initial. -/
theorem solution_walsh (ε : ℝ≥0) (hr : r ∈ Ioc s t) :
    let Y := solution W ε D
    ∃ C : ℝ → Lp ℝ 2 P,
      Columns (Y.state r - (evolve P D.positive.le (r-s) D.initial +
        drift D.positive.le D.rows s r)) C ∧
      ∀ᵐ x ∂spatialMeasure a,
        ∃ hf : MemLp (zeroExtendField (heatIntegrand (D.β.mul Y) s r x)) 2 (noiseMeasure P),
          Approximates W ε (hf.toLp _) (C x) := by
  intro Y
  have hq := Ioc_subset_Icc_self hr
  refine ⟨site W ε D.β Y r,?_,?_⟩
  · rw [show Y.state r = step W ε D Y hq from (solution_solves W ε D r hq).2,
      step,add_sub_cancel_left]
    exact columns W ε D.β Y D.positive hq hr.1
  filter_upwards [domain D.β Y D.positive hq] with x hx
  let h := D.β.predictable Y
  let hf := (heatDomain_iff_memLp h).mp hx
  refine ⟨hf,(equation28 W ε (h.heatIntegrand s r x) hf _).mpr ?_⟩
  rw [site,dite_eq_left hx]
  rfl

end Smooth

namespace Stopped

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}
    {τ : Ω → WithTop ℝ≥0} {T s t r : ℝ≥0} {b σ : Coefficient} {κ : PositiveExponent} {n a : ℝ}
    (L R : Stopped W b σ τ T κ n) (ha : 0 < a) (hk : 2*κ.val < a)
    (hs : s ≤ T) (ht : t ≤ T) (h : PositiveExponent)

theorem auxiliary_limit (hr : r ∈ Icc s t) :
    Tendsto (fun ε => ‖(Smooth.solution W ε (L.comparison R ha hk hs ht h)).state r -
      (L.auxiliary R ha hk hs ht h).state r‖^2) (𝓝 0) (𝓝 0) :=
  Smooth.mean_square_limit W _ hr

end Stopped
end SheTheorem.Linear
