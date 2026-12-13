module
public import SheTheorem.Linear.ItoTerms
public import SheTheorem.Linear.ItoRemainder

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear.Ito
open Moments Point

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {N C V : ℝ≥0 → Ω → ℝ} {s t r : ℝ≥0} {a δ x : ℝ}
    {W : WhiteNoise P F} {ε : ℝ≥0} {D : Data P F s t a} {Y : Trial P F s t a}
    {hd : 0 < δ} {K : ℝ} {q : ℕ → ℝ≥0}

variable [F.IsComplete P] [F.IsRightContinuous]

/-- The scalar expectation identity for the negative-part penalty.
Every occurrence of the process on the right uses the predictable physical field. -/
theorem expectation (h : Decomposition D Y W ε hd x V N) (hr : r ∈ Icc s t) :
    (∫ ω, ψ (smoothed D Y hd x r ω) ∂P) - (∫ ω, ψ (heatAverage (D.initial ω) δ x) ∂P) =
      (∫ ω, driftTerm D Y δ x r ω ∂P) + (1/2:ℝ) * ∫ ω, noiseTerm D Y ε hd x r ω ∂P := by
  have h₁ : (∫ ω, ψ (smoothed D Y hd x r ω) ∂P) = ∫ ω, ψ (V r ω) ∂P :=
    integral_congr_ae ((h.version r hr).mono fun _ hw => congrArg ψ hw.symm)
  have h₂ : (∫ ω, ψ (heatAverage (D.initial ω) δ x) ∂P) = ∫ ω, ψ (V s ω) ∂P := by
    apply integral_congr_ae
    filter_upwards [h.version s ⟨le_rfl,hr.1.trans hr.2⟩] with ω hw
    rw [hw,smoothed,ite_eq_left rfl,initial_formula]
  rw [h₁,h₂]
  have hl := (((move_conv h hr).2).add ((charge_conv h hr).2.const_mul (1/2:ℝ))).add
    (rem_limit h hr)
  rw [add_zero] at hl
  exact tendsto_nhds_unique (tendsto_const_nhds.congr (discrete h hr)) hl

/-- Lemma 2.18, Itô step at a fixed x. The solution and its time sections are
the ones constructed from W, with no positive-sign hypothesis for this identity. -/
theorem solution_expectation (D : Data P F s t a) (W : WhiteNoise P F)
    (ε : ℝ≥0) (hd : 0 < δ) (x : ℝ) (hr : r ∈ Icc s t) :
    let Z := Smooth.solution W ε D
    Integrable (fun ω => ψ (smoothed D Z hd x r ω)) P ∧
    Integrable (fun ω => ψ (heatAverage (D.initial ω) δ x)) P ∧
    Integrable (driftTerm D Z δ x r) P ∧ Integrable (noiseTerm D Z ε hd x r) P ∧
    (∫ ω, ψ (smoothed D Z hd x r ω) ∂P) - (∫ ω, ψ (heatAverage (D.initial ω) δ x) ∂P) =
      (∫ ω, driftTerm D Z δ x r ω ∂P) + (1/2:ℝ) * ∫ ω, noiseTerm D Z ε hd x r ω ∂P := by
  obtain ⟨V,N,h⟩ := solution_decomposition D W ε hd x (hr.1.trans hr.2)
  refine ⟨ψ_int ((v_int h hr).congr (h.version r hr)),ψ_int ?_,
    (move_conv h hr).1,(charge_conv h hr).1,expectation h hr⟩
  exact ((initial_mem D hd x).integrable (by norm_num)).congr
    (Eventually.of_forall (initial_formula D hd x))

end SheTheorem.Linear.Ito
