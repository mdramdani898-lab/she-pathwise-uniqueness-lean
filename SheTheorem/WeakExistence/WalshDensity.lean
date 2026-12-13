module
public import SheTheorem.Moments.MinkowskiFive
public import SheTheorem.WeakExistence.PicardUniform

@[expose] public section
open MeasureTheory Set Filter Topology SheTheorem.Moments
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {X H : SolutionField Ω}

def walshCost : ℝ := 45 * (10/9)^8
theorem walshCost_pos : 0 < walshCost := by unfold walshCost; positivity

omit m in
theorem heat_window {r : ℝ≥0} (hr : r ≤ T) (x : ℝ) :
    timeWindow 0 T (heatIntegrand H 0 r x) = heatIntegrand H 0 r x := by
  funext t ω y
  by_cases ht : t ∈ Ioc 0 T
  · simp [timeWindow,ht]
  · have hn : ¬ (0 < t ∧ t < r) := fun hh => ht ⟨hh.1,hh.2.le.trans hr⟩
    simp [timeWindow,ht,heatIntegrand,delayedConvolutionKernel,convolutionKernel,hn]

omit m in
theorem heat_row (H : SolutionField Ω) (r : ℝ≥0) (x : ℝ) (z : Plane) (ω : Ω) :
    zeroExtendField (heatIntegrand H 0 r x) (z.1,ω,z.2) =
      convolutionKernel r x z * H z.1.toNNReal ω z.2 := by
  by_cases h : 0 < z.1
  · simp [zeroExtendField,heatIntegrand,delayedConvolutionKernel,h,h.le,Real.coe_toNNReal _ h.le]
  simp [zeroExtendField,heatIntegrand,delayedConvolutionKernel,convolutionKernel,h]

/-- A spacetime majorant of the L⁵ norms of square densities controls the
actual L² Walsh integral. This also applies to differences of two kernels. -/
theorem walsh_density [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)
    (hx : PredictableField F X)
    (hm : MemLp (zeroExtendField X) 2 (volume.prod (P.prod volume)))
    (hw : timeWindow 0 T X = X)
    {G : Plane × Ω → ℝ} {J : Plane → ℝ}
    (hi : Integrable G (volume.prod P))
    (he : ∀ z ω, G (z,ω) = zeroExtendField X (z.1,ω,z.2)^2)
    (hj : Integrable J volume)
    (hb : ∀ z, MemLp (fun ω => G (z,ω)) 5 P ∧ lpNorm (fun ω => G (z,ω)) 5 P ≤ J z) :
    let Y := (predictableIntegral W hx hm : Ω → ℝ)
    MemLp Y 10 P ∧ lpNorm Y 10 P ^ 2 ≤ walshCost * ∫ z, J z := by
  have hn : ∀ z, 0 ≤ G z := by rintro ⟨z,ω⟩; rw [he]; exact sq_nonneg _
  have hv := minkowski_five hi hn hj hb
  have hf : ∀ᵐ ω ∂P, windowEnergy X 0 T ω ≠ ∞ :=
    (ae_lt_top ((hx.measurable_pathEnergy T).mono (F.le T) le_rfl)
      (pathEnergy_finite hx hm T)).mono (fun _ h => h.ne)
  have ha : (fun ω => ∫ z, G (z,ω)) =ᵐ[P] fun ω => (windowEnergy X 0 T ω).toReal := by
    filter_upwards [hi.prod_left_ae] with ω hω
    rw [← windowEnergy_as_total,hw,integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun z => hn (z,ω)) hω.1]
    rw [Measure.volume_eq_prod ℝ ℝ,lintegral_prod _ hω.aemeasurable.ennreal_ofReal]
    simp only [he,Real.eNorm_eq_ofReal (sq_nonneg _)]
  have hm' := hv.1.ae_eq ha
  have hx' := walsh_window_ten W hx hf hm'
  have e : predictableIntegral W (hx.timeWindow 0 T) (window_mem hx hf hm') =
      predictableIntegral W hx hm := by
    unfold predictableIntegral
    apply congrArg (closureIntegral W)
    apply Subtype.ext
    apply MemLp.toLp_congr (window_mem hx hf hm') hm
    rw [hw]
  simp only [e] at hx'
  exact ⟨hx'.1,hx'.2.trans (mul_le_mul_of_nonneg_left ((norm_congr ha).symm.le.trans hv.2)
    walshCost_pos.le)⟩

end SheTheorem.Picard
