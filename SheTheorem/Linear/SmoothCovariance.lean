module
public import SheTheorem.Linear.SmoothMeasure
public import SheTheorem.Linear.PointEnergy

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear.Smooth
open WeightedConvolution

def cell (D : SpatialCell) : ℝ → ℝ := D.carrier.indicator (fun _ => 1)
def profile (ε : ℝ≥0) (D : SpatialCell) := heatAverage (cell D) ε
def covariance (ε : ℝ≥0) (D E : SpatialCell) :=
  ∫ y, profile ε D y * profile ε E y

theorem cell_meas (D : SpatialCell) : Measurable (cell D) := measurable_const.indicator D.measurable

theorem profile_mem (ε : ℝ≥0) (D : SpatialCell) : MemLp (profile ε D) 2 volume := by
  have h : MemLp (cell D) 2 (spatialMeasure 0) := by
    rw [measure_zero]
    exact memLp_indicator_const 2 D.measurable.nullMeasurableSet 1 (.inr D.finiteVolume)
  rw [← measure_zero]
  exact (heatAverage_L2 le_rfl ε.property (cell_meas D) h).1

theorem profile_pos {ε : ℝ≥0} (he : 0 < ε) (D : SpatialCell) (y : ℝ) :
    profile ε D y = ∫ z in D.carrier, heatKernel ε (y-z) := by
  rw [profile,heatAverage_eq_sub _ (show (0:ℝ) < ε from he),← integral_indicator D.measurable]
  simp [cell,indicator]

theorem covariance_zero (D E : SpatialCell) :
    covariance 0 D E = volume.real (D.carrier ∩ E.carrier) := by
  have h : (fun y => profile 0 D y * profile 0 E y) =
      (D.carrier ∩ E.carrier).indicator (fun _ => (1:ℝ)) := by
    funext y
    by_cases hd : y ∈ D.carrier <;> by_cases he : y ∈ E.carrier <;>
      simp [profile,cell,hd,he]
  rw [covariance,h,integral_indicator (D.measurable.inter E.measurable)]
  simp

theorem covariance_pos {ε : ℝ≥0} (he : 0 < ε) (D E : SpatialCell) :
    covariance ε D E =
      ∫ z in D.carrier, ∫ y in E.carrier, heatKernel (2 * ε) (z-y) := by
  have hp : (0:ℝ) < ε := he
  let f (p : ℝ × ℝ) := heatKernel ε (p.1-p.2) * profile ε E p.1
  have hm : Measurable (profile ε E) :=
    (smooth_measurable (g := fun _ : Unit => cell E)
      ((cell_meas E).comp measurable_snd) ε).comp
        ((measurable_const (a := ())).prodMk measurable_id')
  have hf : Measurable f := ((continuous_heatKernel hp).measurable.comp
    (measurable_fst.sub measurable_snd)).mul (hm.comp measurable_fst)
  have hi : Integrable f (volume.prod (volume.restrict D.carrier)) := by
    rw [integrable_prod_iff hf.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun y =>
      ((integrable_heatKernel_sub hp y).restrict).mul_const (profile ε E y),?_⟩
    refine ((profile_mem ε D).integrable_mul (profile_mem ε E)).norm.congr
      (Eventually.of_forall fun y => ?_)
    have hh : 0 ≤ profile ε D y := by
      rw [profile_pos he]
      exact integral_nonneg fun _ => heatKernel_nonneg _ _
    simp only [f,Pi.mul_apply,norm_mul,Real.norm_of_nonneg hh,integral_mul_const,
      Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    rw [profile_pos he D]
  rw [covariance]
  simp_rw [profile_pos he D,← integral_mul_const]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [] with z
  have hI : Integrable (fun y => heatKernel (ε+ε:ℝ) (z-y) * cell E y) := by
    simpa [cell,indicator] using! ((integrable_heatKernel_sub (add_pos hp hp) z).indicator E.measurable)
  have h := heatAverage_add_at hp hp (cell_meas E) z hI
  rw [heatAverage_eq_sub _ hp,heatAverage_eq_sub _ (add_pos hp hp)] at h
  rw [two_mul,← integral_indicator E.measurable]
  convert h using 1
  · apply integral_congr_ae
    filter_upwards [] with y
    rw [show y-z = -(z-y) by ring,heatKernel_neg]
    rfl
  simp [cell,indicator]

end SheTheorem.Linear.Smooth
