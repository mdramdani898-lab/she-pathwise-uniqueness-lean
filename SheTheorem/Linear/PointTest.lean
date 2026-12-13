module
public import SheTheorem.Linear.PointKernel

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear.Point
open WeightedConvolution

variable {a δ : ℝ}

/-- A fixed spatial functional, with a density relative to Lebesgue measure. -/
structure Probe (a : ℝ) where
  pos : 0 < a
  k : ℝ → ℝ
  cont : Continuous k
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖k z‖ ≤ C * stabilityWeight a z

def heat (ha : 0 < a) (hd : 0 < δ) (x : ℝ) : Probe a where
  pos := ha
  k z := heatKernel δ (x-z)
  cont := (continuous_heatKernel hd).comp (continuous_const.sub continuous_id')
  bound := by
    obtain ⟨C,hC,h⟩ := envelope ha hd x
    exact ⟨C,hC,fun z => (h x (by simp) z).1⟩

def second (ha : 0 < a) (hd : 0 < δ) (x : ℝ) : Probe a where
  pos := ha
  k z := kernelDD δ (x-z)
  cont := (continuous_kernelDD hd).comp (continuous_const.sub continuous_id')
  bound := by
    obtain ⟨C,hC,h⟩ := envelope ha hd x
    exact ⟨C,hC,fun z => (h x (by simp) z).2.2⟩

namespace Probe
variable (L : Probe a)

def test (f : ℝ → ℝ) := ∫ z, L.k z * f z

theorem dual_mem : MemLp (fun z => L.k z / stabilityWeight a z) 2 (spatialMeasure a) := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial L.pos
  obtain ⟨C,_,h⟩ := L.bound
  refine (memLp_const (μ := spatialMeasure a) (p := 2) C).of_le
    (L.cont.div (continuous_stabilityWeight a) (fun z => (stabilityWeight_pos a z).ne')).aestronglyMeasurable ?_
  filter_upwards [] with z
  rw [norm_div,Real.norm_of_nonneg (stabilityWeight_pos a z).le]
  exact ((div_le_iff₀ (stabilityWeight_pos a z)).mpr (h z)).trans (le_abs_self _)

def eval : Space a →L[ℝ] ℝ := innerSL ℝ (L.dual_mem.toLp _)

theorem eval_eq (X : Space a) {f : ℝ → ℝ} (hf : (X : ℝ → ℝ) =ᵐ[spatialMeasure a] f) :
    L.eval X = L.test f := by
  rw [eval,innerSL_apply_apply,L2.inner_def,spatial_integral]
  apply integral_congr_ae
  filter_upwards [(volume_ac a).ae_eq hf,(volume_ac a).ae_eq L.dual_mem.coeFn_toLp] with z h₁ h₂
  rw [Real.inner_apply,h₁,h₂]
  field_simp [(stabilityWeight_pos a z).ne']

theorem integrable {f : ℝ → ℝ} (hf : MemLp f 2 (spatialMeasure a)) :
    Integrable (fun z => L.k z * f z) := by
  have h := spatial_integrable_iff.mp (L.dual_mem.integrable_mul hf)
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.mul_apply]
  field_simp [(stabilityWeight_pos a z).ne']

end Probe

theorem heat_eval (ha : 0 < a) (hd : 0 < δ) (x : ℝ) (f : ℝ → ℝ) :
    (heat ha hd x).test f = heatAverage f δ x := (heatAverage_eq_sub f hd x).symm

private theorem differentiate (ha : 0 < a) {g k f : ℝ → ℝ}
    (hf : MemLp f 2 (spatialMeasure a)) (hg : Continuous g) (hk : Continuous k)
    (hd : ∀ y, HasDerivAt g (k y) y) (x : ℝ)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, |u-x| ≤ 1 → ∀ z,
      ‖g (u-z)‖ ≤ C * stabilityWeight a z ∧ ‖k (u-z)‖ ≤ C * stabilityWeight a z) :
    HasDerivAt (fun u => ∫ z, g (u-z) * f z) (∫ z, k (x-z) * f z) x := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial ha
  obtain ⟨C,hC,h⟩ := hb
  let L : Probe a := ⟨ha,fun z => g (x-z),hg.comp (continuous_const.sub continuous_id'),
    C,hC,fun z => (h x (by simp) z).1⟩
  have hm := hf.aestronglyMeasurable.mono_ac (volume_ac a)
  have hi := (spatial_integrable_iff.mp (hf.integrable (by norm_num))).norm.const_mul C
  let S := Metric.ball x 1
  have hd' (z : ℝ) (u : ℝ) (_ : u ∈ S) :
      HasDerivAt (fun v => g (v-z)*f z) (k (u-z)*f z) u := by
    simpa only [Function.comp_def,mul_one] using
      ((hd (u-z)).comp u ((hasDerivAt_id' u).sub_const z)).mul_const (f z)
  have hw (z : ℝ) (u : ℝ) (hu : u ∈ S) :
      ‖k (u-z)*f z‖ ≤ C * ‖stabilityWeight a z * f z‖ := by
    rw [Metric.mem_ball,Real.dist_eq] at hu
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (stabilityWeight_pos a z).le,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h u hu.le z).2 (norm_nonneg _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u z => g (u-z) * f z) (F' := fun u z => k (u-z) * f z)
    (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun u =>
      (hg.comp (continuous_const.sub continuous_id')).aestronglyMeasurable.mul hm)
    (L.integrable hf) ((hk.comp (continuous_const.sub continuous_id')).aestronglyMeasurable.mul hm)
    (Eventually.of_forall hw) hi (Eventually.of_forall hd')).2

theorem first_derivative (ha : 0 < a) (hd : 0 < δ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (spatialMeasure a)) (x : ℝ) :
    HasDerivAt (heatAverage f δ) (∫ z, kernelD δ (x-z)*f z) x := by
  rw [show heatAverage f δ = fun y => ∫ z, heatKernel δ (y-z)*f z from
    funext (heatAverage_eq_sub f hd)]
  apply differentiate ha hf (continuous_heatKernel hd) (continuous_kernelD hd) (hasDerivAt_heatKernel hd)
  obtain ⟨C,hC,h⟩ := envelope ha hd x
  exact ⟨C,hC,fun y hy z => ⟨(h y hy z).1,(h y hy z).2.1⟩⟩

theorem second_derivative (ha : 0 < a) (hd : 0 < δ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (spatialMeasure a)) (x : ℝ) :
    HasDerivAt (deriv (heatAverage f δ)) ((second ha hd x).test f) x := by
  rw [show deriv (heatAverage f δ) = fun u => ∫ z, kernelD δ (u-z)*f z from
    funext fun u => (first_derivative ha hd hf u).deriv]
  obtain ⟨C,hC,h⟩ := envelope ha hd x
  exact differentiate ha hf (continuous_kernelD hd) (continuous_kernelDD hd)
    (hasDerivAt_kernelD hd) x ⟨C,hC,fun y hy z => (h y hy z).2⟩

/-- The spatial derivatives fall only on the Gaussian, even for a rough L² input. -/
theorem second_eq (ha : 0 < a) (hd : 0 < δ) (x : ℝ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (spatialMeasure a)) :
    deriv (deriv (heatAverage f δ)) x = (second ha hd x).test f :=
  (second_derivative ha hd hf x).deriv

end SheTheorem.Linear.Point
