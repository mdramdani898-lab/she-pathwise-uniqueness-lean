module
public import SheTheorem.WeightedHeatComposition
public import SheTheorem.ConvolutionRestart

@[expose] public section
open MeasureTheory Set Filter Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.WeightedConvolution

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {a : ℝ} {s d r : ℝ≥0}

abbrev State (P : Measure Ω) (a : ℝ) := Lp (Space a) 2 P

def evolve (P : Measure Ω) (ha : 0 ≤ a) (t : ℝ≥0) : State P a →L[ℝ] State P a :=
  (heatOp ha t.property).compLpL 2 P

theorem evolve_sub (P : Measure Ω) (ha : 0 ≤ a) (hdr : d ≤ r) :
    evolve P ha (r-d) =
      (heatOp ha (sub_nonneg.mpr (show (d:ℝ) ≤ r from hdr))).compLpL 2 P := by
  have he (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) (h : t = u) :
      (heatOp ha ht).compLpL 2 P = (heatOp ha hu).compLpL 2 P := by subst u; rfl
  exact he _ _ (r-d).property _ (NNReal.coe_sub hdr)

theorem evolve_add (ha : 0 ≤ a) (t u : ℝ≥0) (X : State P a) :
    evolve P ha t (evolve P ha u X) = evolve P ha (t+u) X := by
  apply Lp.ext
  unfold evolve
  filter_upwards [(heatOp ha t.property).coeFn_compLpL
      ((heatOp ha u.property).compLpL 2 P X),
    (heatOp ha u.property).coeFn_compLpL X,(heatOp ha (t+u).property).coeFn_compLpL X]
    with ω hx hy hz
  rw [hx,hy,hz]
  exact heatOp_add ha t.property u.property _

theorem evolve_zero (ha : 0 ≤ a) (X : State P a) : evolve P ha 0 X = X := by
  apply Lp.ext
  filter_upwards [(heatOp ha (0 : ℝ≥0).property).coeFn_compLpL X] with ω hx
  exact hx.trans (heatOp_zero ha _)

def driftAt (ha : 0 ≤ a) (G : ℝ≥0 → State P a) (t : ℝ≥0) (q : ℝ) :=
  evolve P ha (t - q.toNNReal) (G q.toNNReal)

def drift (ha : 0 ≤ a) (G : ℝ≥0 → State P a) (s t : ℝ≥0) : State P a :=
  ∫ q in Ioc (s:ℝ) (t:ℝ), driftAt ha G t q

/-- Deterministic Fubini in the Bochner space. The two integrability
obligations concern only the original windows, not the restarted term. -/
theorem drift_restart (ha : 0 ≤ a) (G : ℝ≥0 → State P a) (hs : s ≤ d) (hdr : d ≤ r)
    (hd : IntegrableOn (driftAt ha G d) (Ioc (s:ℝ) (d:ℝ)))
    (hr : IntegrableOn (driftAt ha G r) (Ioc (s:ℝ) (r:ℝ))) :
    drift ha G s r = evolve P ha (r-d) (drift ha G s d) + drift ha G d r := by
  have hs' : (s:ℝ) ≤ d := hs
  have hr' : (d:ℝ) ≤ r := hdr
  unfold drift
  rw [← Ioc_union_Ioc_eq_Ioc hs' hr',setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc (hr.mono_set (Ioc_subset_Ioc le_rfl hr'))
      (hr.mono_set (Ioc_subset_Ioc hs' le_rfl)),
    ← (evolve P ha (r-d)).integral_comp_comm hd.integrable]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro q hq
  have hqd : q.toNNReal ≤ d := by
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ (s.property.trans hq.1.le)]
    exact hq.2
  have he : r-d + (d-q.toNNReal) = r-q.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add,NNReal.coe_sub hdr,NNReal.coe_sub hqd,NNReal.coe_sub (hqd.trans hdr)]
    ring
  simp only [driftAt,evolve_add,he]

variable [IsProbabilityMeasure P] {B : SolutionField Ω}

/-- Restart from the two original fixed-time mild identities in L²(P;Hρ).
The initial datum is embedded as a constant random variable. -/
theorem mild_restart (W : WhiteNoise P F) (h : PredictableField F B)
    (ha : 0 < a) (f : CTem) (G : ℝ≥0 → State P a) (hdr : d ≤ r)
    (hd : IntegrableOn (driftAt ha.le G d) (Ioc 0 (d:ℝ)))
    (hr : IntegrableOn (driftAt ha.le G r) (Ioc 0 (r:ℝ)))
    (id₀ : FiniteInput P B 0 d a) (ir : FiniteInput P B 0 r a)
    {Ud Ur : State P a}
    (hUd : Ud = evolve P ha.le d (Lp.const 2 P (initialClass ha f)) +
      drift ha.le G 0 d + convolution W h ha.le id₀)
    (hUr : Ur = evolve P ha.le r (Lp.const 2 P (initialClass ha f)) +
      drift ha.le G 0 r + convolution W h ha.le ir) :
    Ur = evolve P ha.le (r-d) Ud + drift ha.le G d r +
      convolution W h ha.le (ir.tail (show 0 ≤ d from bot_le)) := by
  rw [hUr,hUd,convolution_restart W h ha.le hdr id₀ bot_le ir,
    ← evolve_sub P ha.le hdr,drift_restart ha.le G (s := 0) bot_le hdr hd hr,
    map_add,map_add,evolve_add,tsub_add_cancel_of_le hdr]
  abel

end SheTheorem.WeightedConvolution
