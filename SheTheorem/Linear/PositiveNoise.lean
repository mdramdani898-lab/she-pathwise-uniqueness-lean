module
public import SheTheorem.Linear.PositiveInput
public import SheTheorem.Linear.PositiveLimits

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear.Ito
open WeightedConvolution HilbertIntegral Point

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a : ℝ} {δ ε : ℝ≥0}
    {D : Data P F s t a} {Y : Trial P F s t a} {W : WhiteNoise P F}


abbrev Wide (Ω : Type*) := (ℝ × ℝ × Ω) × ℝ
abbrev Site (Ω : Type*) := (ℝ × Ω) × ℝ
def proj (z : Wide Ω) : Site Ω := (z.1.2,z.2)
def collapse (f : Wide Ω → ℝ) (z : Site Ω) := ∫ y, f ((y,z.1),z.2)

theorem collapse_eq {f : Wide Ω → ℝ} (hi : Integrable f (large P a s r)) :
    Integrable (collapse f) (joint P a s r) ∧
      (∫ z, f z ∂large P a s r) = ∫ z, collapse f z ∂joint P a s r := by
  let mp := measurePreserving_prodAssoc (volume : Measure ℝ) (times P s r) (spatialMeasure a)
  have hx := (mp.symm.integrable_comp_emb MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr hi
  refine ⟨hx.integral_prod_right,?_⟩
  erw [← mp.symm.integral_comp MeasurableEquiv.prodAssoc.symm.measurableEmbedding,
    integral_prod_symm _ hx]
  rfl

theorem lift_ae {p : Site Ω → Prop} (h : ∀ᵐ z ∂joint P a s r, p z) :
    ∀ᵐ z ∂large P a s r, p (proj z) := by
  let mp := measurePreserving_prodAssoc (volume : Measure ℝ) (times P s r) (spatialMeasure a)
  exact mp.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae h)

def correction (D : Data P F s t a) (Y : Trial P F s t a) (ε δ : ℝ≥0) (z : Wide Ω) :=
  ψ₂ (avg (rows Y.field) δ (proj z)) * (avg (raw D Y ε) δ z)^2

theorem correction_int (D : Data P F s t a) (Y : Trial P F s t a) (he : 0 < ε)
    (δ : ℝ≥0) (hr : r ≤ t) : Integrable (correction D Y ε δ) (large P a s r) :=
  corr_int ((avg_meas (rows_m Y.pred) δ).comp (measurable_fst.snd.prodMk measurable_snd))
    (avg_mem D.positive (raw_m D Y he) (raw_mem D Y he hr) δ)

def c₀ (D : Data P F s t a) (Y : Trial P F s t a) (ε : ℝ≥0) (z : Wide Ω) :=
  ψ₂ (Function.uncurry (rows Y.field) (proj z)) * (Function.uncurry (raw D Y ε) z)^2

theorem c₀_int (D : Data P F s t a) (Y : Trial P F s t a) (he : 0 < ε)
    (hr : r ≤ t) : Integrable (c₀ D Y ε) (large P a s r) :=
  corr_int ((rows_m Y.pred).comp (measurable_fst.snd.prodMk measurable_snd))
    (raw_mem D Y he hr)

theorem correction_limit (D : Data P F s t a) (Y : Trial P F s t a) (he : 0 < ε)
    (hr : r ≤ t) {u : ℕ → ℝ≥0} (hu : Tendsto u atTop (𝓝 0))
    (hl : ∀ᵐ z ∂joint P a s r, Tendsto (fun n => avg (rows Y.field) (u n) z) atTop
      (𝓝 (Function.uncurry (rows Y.field) z))) :
    Tendsto (fun n => ∫ z, correction D Y ε (u n) z ∂large P a s r) atTop
      (𝓝 (∫ z, c₀ D Y ε z ∂large P a s r)) := by
  have hi := raw_mem D Y he hr
  have hm := raw_m D Y he
  exact corr_limit (b := fun z => Function.uncurry (rows Y.field) (proj z))
    (c := fun n z => avg (rows Y.field) (u n) (proj z)) hi
    (fun n => avg_mem D.positive hm hi (u n)) ((avg_limit D.positive hm hi).comp hu)
    (fun n => (avg_meas (rows_m Y.pred) (u n)).comp (measurable_fst.snd.prodMk measurable_snd))
    (lift_ae hl)

def factor (D : Data P F s t a) (ε : ℝ≥0) := 3 * (D.β.K : ℝ)^2 * heatKernel (2 * ε) 0

theorem c₀_le (D : Data P F s t a) (Y : Trial P F s t a) (he : 0 < ε)
    (hr : r ≤ t) :
    1/2 * (∫ z, c₀ D Y ε z ∂large P a s r) ≤
      factor D ε * ∫ z, ψ (Function.uncurry (rows Y.field) z) ∂joint P a s r := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial D.positive
  obtain ⟨hi,hh⟩ := collapse_eq (c₀_int D Y he hr)
  have hj := ψ_int ((rows_mem Y D.positive hr).integrable (by norm_num))
  rw [hh,← integral_const_mul,← integral_const_mul]
  refine integral_mono_ae (hi.const_mul _) (hj.const_mul _) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc))] with z hz
  simp only [collapse,c₀,proj,integral_const_mul,← mul_assoc]
  exact correction_bound D Y he ⟨(clock_mem hz).1,(clock_mem hz).2.trans hr⟩ z.1.2 z.2

end SheTheorem.Linear.Ito
