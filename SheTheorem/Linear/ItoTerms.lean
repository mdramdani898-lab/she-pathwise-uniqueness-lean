module
public import SheTheorem.Linear.ItoStep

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


def rate (G : SolutionField Ω) (ω : Ω) (q : ℝ) := ∫ y, G q.toNNReal ω y ^ 2

def driftTerm (D : Data P F s t a) (Y : Trial P F s t a) (δ x : ℝ) (r : ℝ≥0) (ω : Ω) :=
  area (fun q => ψ₁ (heatAverage (Y.field q.toNNReal ω) δ x) * physical D Y δ x (q,ω)) s r

def noiseTerm (D : Data P F s t a) (Y : Trial P F s t a) (ε : ℝ≥0)
    (hd : 0 < δ) (x : ℝ) (r : ℝ≥0) (ω : Ω) :=
  area (fun q => ψ₂ (heatAverage (Y.field q.toNNReal ω) δ x) *
    rate (Kδ D Y ε hd x) ω q) s r

variable (h : Decomposition D Y W ε hd x V N)
include h

/-- The continuous modification and the physical convolution agree for
almost every time on almost every path, including for a nonseparable Ω. -/
theorem version_paths (hr : r ∈ Icc s t) :
    ∀ᵐ ω ∂P, ∀ᵐ q ∂clock s r, V q.toNNReal ω = heatAverage (Y.field q.toNNReal ω) δ x := by
  let clamp (q : ℝ) := max s (min q.toNNReal r)
  have hcl (q) : clamp q ∈ Icc s t :=
    ⟨le_max_left ..,max_le (hr.1.trans hr.2) ((min_le_right ..).trans hr.2)⟩
  have hc : Continuous clamp := continuous_const.max (continuous_real_toNNReal.min continuous_const)
  let Z (q : ℝ) := V (clamp q)
  have hz : Measurable (Function.uncurry Z) :=
    measurable_uncurry_of_continuous_of_measurable (u := Z)
      (fun ω => (h.paths ω).comp_continuous hc hcl) (fun q => v_meas h (hcl q))
  let L := heat D.positive hd x
  have hq : ∀ᵐ q ∂clock s r, clamp q = q.toNNReal := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hw
    have h' := clock_mem hw
    unfold clamp
    rw [min_eq_left h'.2,max_eq_right h'.1.le]
  have he : ∀ᵐ q ∂clock s r, ∀ᵐ ω ∂P, Z q ω = Point.read L Y.field (q,ω) := by
    filter_upwards [hq,ae_restrict_mem measurableSet_Ioc] with q he hw
    have h' := clock_mem hw
    filter_upwards [h.version q.toNNReal ⟨h'.1.le,h'.2.trans hr.2⟩] with ω hv
    unfold Z
    rw [he,hv,smoothed,ite_eq_right h'.1.ne',Point.read]
    exact (heat_eval _ _ _ _).symm
  have ha := (Measure.ae_ae_comm (p := fun q ω => Z q ω = Point.read L Y.field (q,ω))
    (measurableSet_eq_fun hz (measurable_read L Y.pred))).mp he
  filter_upwards [ha] with ω hw
  filter_upwards [hw,hq] with q he hq'
  unfold Z at he
  rw [hq',Point.read,show L = heat D.positive hd x from rfl,heat_eval] at he
  exact he

theorem rate_paths (hr : r ∈ Icc s t) :
    ∀ᵐ ω ∂P, Integrable (rate (Kδ D Y ε hd x) ω) (clock s r) ∧
      variation (rate (Kδ D Y ε hd x) ω) s r = realEnergy (Kδ D Y ε hd x) r ω := by
  let G := Kδ D Y ε hd x
  have hp := kernel_pred D Y (heat D.positive hd x) ε
  have hf := kernel_mem D Y (heat D.positive hd x) ε
  have hh : ∀ᵐ ω ∂P, pathEnergy G r ω < ∞ :=
    ae_lt_top ((hp.measurable_pathEnergy r).mono (F.le r) le_rfl) (pathEnergy_finite hp hf r)
  filter_upwards [hh,h.energy] with ω hw he
  constructor
  · have hm := hp.measurable_spatialEnergy ω
    have hi : Integrable (fun q => (spatialEnergy G ω q).toReal) (clock 0 r) :=
      integrable_toReal_of_lintegral_ne_top hm.aemeasurable hw.ne
    have hn : ∀ᵐ q ∂clock 0 r, spatialEnergy G ω q < ∞ := ae_lt_top hm hw.ne
    refine on_sub (hi.congr (g := rate G ω) ?_) bot_le le_rfl
    exact hn.mono fun q hq => spatial_real hp ω q hq.ne
  rw [he r hr.1,variation,area]
  apply integral_congr_ae
  filter_upwards with q
  exact Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)

theorem move_conv (hr : r ∈ Icc s t) :
    Integrable (driftTerm D Y δ x r) P ∧
    Tendsto (fun n => ∫ ω, sums s r (move V N ω) n ∂P)
      atTop (𝓝 (∫ ω, driftTerm D Y δ x r ω ∂P)) := by
  let f (ω : Ω) (q : ℝ) := physical D Y δ x (q,ω)
  have hi : Integrable (fun ω => variation (f ω) s r) P :=
    ((restrict_mem (physical_mem D Y hd x) hr.2).integrable (by norm_num)).norm.integral_prod_right
  have hm (n) := (sums_integral hr n (fun _ _ hu hv huv => (step h hu hv huv).1)).1
  have hb : ∀ᵐ ω ∂P, (∀ n, |sums s r (move V N ω) n| ≤ 1 * variation (f ω) s r) ∧
      Tendsto (sums s r (move V N ω)) atTop (𝓝 (driftTerm D Y δ x r ω)) := by
    filter_upwards [h.equation33,version_paths h hr] with ω hw he
    have ha := move_sums (f := f ω) (K := heatAverage (D.initial ω) δ x)
      hr.1 (on_sub hw.1 le_rfl hr.2) ((h.paths ω).mono (Icc_subset_Icc le_rfl hr.2))
      (h.continuous ω) (fun u hu => hw.2 u ⟨hu.1,hu.2.trans hr.2⟩)
    refine ⟨ha.1,?_⟩
    have eq : driftTerm D Y δ x r ω =
        area (fun q => ψ₁ (V q.toNNReal ω) * f ω q) s r := by
      apply integral_congr_ae
      filter_upwards [he] with q hq
      rw [hq]
    rw [eq]; exact ha.2
  constructor
  · apply (hi.const_mul 1).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hm n).aestronglyMeasurable)
        (hb.mono fun _ hw => hw.2))
    filter_upwards [hb] with ω hw
    exact le_of_tendsto hw.2.norm (Eventually.of_forall hw.1)
  exact tendsto_integral_of_dominated_convergence _ (fun n => (hm n).aestronglyMeasurable)
    (hi.const_mul 1) (fun n => hb.mono fun ω hw => hw.1 n) (hb.mono fun ω hw => hw.2)

theorem charge_conv (hr : r ∈ Icc s t) :
    Integrable (noiseTerm D Y ε hd x r) P ∧
    Tendsto (fun n => ∫ ω, sums s r (charge V (realEnergy (Kδ D Y ε hd x)) ω) n ∂P)
      atTop (𝓝 (∫ ω, noiseTerm D Y ε hd x r ω ∂P)) := by
  let G := Kδ D Y ε hd x
  have hm (n) := (sums_integral hr n (fun _ _ hu hv huv => (step h hu hv huv).2.1)).1
  have hb : ∀ᵐ ω ∂P, (∀ n, |sums s r (charge V (realEnergy G) ω) n| ≤
      6 * realEnergy G r ω) ∧ Tendsto (sums s r (charge V (realEnergy G) ω))
        atTop (𝓝 (noiseTerm D Y ε hd x r ω)) := by
    filter_upwards [h.energy,rate_paths h hr,version_paths h hr] with ω hw hf he
    have ha := charge_sums (C := realEnergy G) hr.1 hf.1
      ((h.paths ω).mono (Icc_subset_Icc le_rfl hr.2)) (fun u hu => hw u hu.1)
    refine ⟨fun n => (ha.1 n).trans_eq (congrArg (6 * ·) hf.2),?_⟩
    have eq : noiseTerm D Y ε hd x r ω =
        area (fun q => ψ₂ (V q.toNNReal ω) * rate G ω q) s r := by
      apply integral_congr_ae
      filter_upwards [he] with q hq
      rw [hq]
    rw [eq]; exact ha.2
  constructor
  · apply ((c_int h r).const_mul 6).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hm n).aestronglyMeasurable)
        (hb.mono fun _ hw => hw.2))
    filter_upwards [hb] with ω hw
    exact le_of_tendsto hw.2.norm (Eventually.of_forall hw.1)
  exact tendsto_integral_of_dominated_convergence _ (fun n => (hm n).aestronglyMeasurable)
    ((c_int h r).const_mul 6) (fun n => hb.mono fun ω hw => hw.1 n) (hb.mono fun ω hw => hw.2)

end SheTheorem.Linear.Ito
