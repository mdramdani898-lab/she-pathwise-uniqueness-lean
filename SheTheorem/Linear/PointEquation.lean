module
public import SheTheorem.Linear.PointData
public import SheTheorem.Linear.SmoothSolution

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear.Point
open WeightedConvolution HilbertIntegral

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t r q : ℝ≥0} {a δ : ℝ}
    {W : WhiteNoise P F} {ε : ℝ≥0} {u : Lp ℝ 2 P} {v : FieldL2 P}
    (D : Data P F s t a) (Y : Trial P F s t a)

theorem test_step (hy : Smooth.Solves W ε D Y) (hr : r ∈ Icc s t)
    {g : Ω → ℝ → ℝ} (hm : Measurable (Function.uncurry g)) (hx : Represents D.initial g)
    (hv : Dual W ε u v) (L : Probe a) (hq : q ∈ Ioc s r) :
    test u L (Y.state q) =
      response (prodSpace P a) (fun _ => s) Prod.snd (density a u g) L q +
      response (base P a s r) Prod.fst site (mass D u) L q +
      response (noiseMeasure P) (arrival s r) site (load D Y v r) L q := by
  rw [(hy q ⟨hq.1.le,hq.2.trans hr.2⟩).2,Smooth.step,map_add,map_add,
    start_response D hm hx u L hq.1.le,force_response D u L hr.2 hq.2,
    random_response D Y hv L hr hq]

theorem test_decomposition (hy : Smooth.Solves W ε D Y) (hr : r ∈ Icc s t)
    (u : Lp ℝ 2 P) (hd : 0 < δ) (x : ℝ) :
    test u (heat D.positive hd x) (Y.state r) =
      test u (heat D.positive hd x) D.initial +
      (1/2:ℝ) * (∫ q, test u (second D.positive hd x) (Y.state q.toNNReal) ∂clock s r) +
      (∫ d, ∫ ω, u ω * read (heat D.positive hd x) D.forcing (d,ω) ∂P ∂clock s r) +
      ⟪u,integralUpTo W (kernel_pred D Y (heat D.positive hd x) ε)
        (kernel_mem D Y (heat D.positive hd x) ε) r⟫_ℝ := by
  obtain ⟨v,hv⟩ := dual_exists W ε u
  rw [random_entry D Y hv _ hr]
  rcases hr.1.eq_or_lt with he|hs
  · subst r
    rw [(hy s hr).2,Smooth.step_start W ε D Y hr.2]
    simp [clock,entry,load,zeroExtendField,timeWindow]
  obtain ⟨g,hm,hx⟩ := initial_repr D
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial D.positive
  let L := second D.positive hd x
  have h₁ := start_source D hm hx u hr.1
  have h₂ := force_source D u hr.2
  have h₃ := random_source D Y v hr
  let f := response (prodSpace P a) (fun _ => s) Prod.snd (density a u g) L
  let b := response (base P a s r) Prod.fst site (mass D u) L
  let n := response (noiseMeasure P) (arrival s r) site (load D Y v r) L
  have hf : Integrable f (clock s r) := (h₁.spacetime L).integral_prod_left
  have hb : Integrable b (clock s r) := (h₂.spacetime L).integral_prod_left
  have hn : Integrable n (clock s r) := (h₃.spacetime L).integral_prod_left
  have he : (∫ q, test u L (Y.state q.toNNReal) ∂clock s r) =
      (∫ q, f q ∂clock s r) + (∫ q, b q ∂clock s r) + (∫ q, n q ∂clock s r) := by
    erw [← integral_add hf hb,← integral_add (hf.add hb) hn]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    have eq := test_step D Y hy hr hm hx hv L (clock_mem hq)
    rw [Real.coe_toNNReal _ (s.property.trans hq.1.le)] at eq
    exact eq
  rw [test_step D Y hy hr hm hx hv _ ⟨hs,le_rfl⟩,start_entry D hm hx,
    ← force_entry D u _ hr.2,he]
  have e₁ := h₁.formula D.positive hd x
  have e₂ := h₂.formula D.positive hd x
  have e₃ := h₃.formula D.positive hd x
  dsimp only [f,b,n,L]
  linarith only [e₁,e₂,e₃]

end SheTheorem.Linear.Point
