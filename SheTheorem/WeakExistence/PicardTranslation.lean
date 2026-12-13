module
public import SheTheorem.WeakExistence.PicardInitial
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard

abbrev Plane := ℝ × ℝ
abbrev PlaneL2 := Lp ℝ 2 (volume : Measure Plane)
variable {T : ℝ≥0}

def shift (q : Site T) : C(Plane,Plane) :=
  ⟨fun z => z + ((T : ℝ) - q.1.val, -q.2), continuous_id.add continuous_const⟩

theorem shift_mp (q : Site T) : MeasurePreserving (shift q) volume volume := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact (measurePreserving_add_right volume ((T:ℝ) - q.1.val)).prod
    (measurePreserving_add_right volume (-q.2))

def tilt (T : ℝ≥0) (a : ℝ) (z : Plane) :=
  delayedConvolutionKernel 0 T 0 z * Real.exp (a*z.2)

theorem tilt_mem (T : ℝ≥0) (a : ℝ) : MemLp (tilt T a) 2 volume := by
  have hm : Measurable (tilt T a) := (measurable_delayedConvolutionKernel 0 T 0).mul
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd))
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have h := (delayedConvolutionKernel_exp_tilt (s := 0) le_rfl T.property 0 (2*a)).1
  simp only [tilt,mul_pow, sq (Real.exp _), ← Real.exp_add, two_mul,add_mul] at h ⊢
  exact h

def shifted (a : ℝ) (q : Site T) : PlaneL2 :=
  Real.exp (a*q.2) • Lp.compMeasurePreserving (shift q) (shift_mp q) ((tilt_mem T a).toLp _)

theorem continuous_shifted (a : ℝ) : Continuous (shifted (T := T) a) := by
  have hc : Continuous (shift (T := T)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : Site T × Plane => p.2 + ((T:ℝ) - p.1.1.val,-p.1.2))
    fun_prop
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).smul
    (continuous_const.compMeasurePreservingLp hc shift_mp (by norm_num))

def K (q : Site T) (z : Plane) := delayedConvolutionKernel 0 q.1.val q.2 z

theorem shifted_ae (a : ℝ) (q : Site T) :
    ∀ᵐ z ∂(volume : Measure Plane), 0 < z.1 →
      shifted a q z = K q z * Real.exp (a*z.2) := by
  have h := tilt_mem T a
  filter_upwards [Lp.coeFn_smul (Real.exp (a*q.2)) (Lp.compMeasurePreserving (shift q)
    (shift_mp q) (h.toLp _)), Lp.coeFn_compMeasurePreserving (h.toLp _) (shift_mp q),
    (shift_mp q).quasiMeasurePreserving.ae h.coeFn_toLp] with z e e' e'' hz
  have hs : (shift q z).1 = z.1 + ((T:ℝ) - q.1.val) := rfl
  have hy : (shift q z).2 = z.2 + -q.2 := rfl
  have hq : (q.1.val : ℝ) ≤ T := q.1.property
  have hp : 0 < (shift q z).1 := by rw [hs]; linarith
  have ht : (shift q z).1 < (T:ℝ) ↔ z.1 < (q.1.val : ℝ) := by rw [hs]; constructor <;> intro <;> linarith
  simp only [shifted, e, Pi.smul_apply, smul_eq_mul, e', Function.comp_apply, e'',
    tilt,K, delayedConvolutionKernel,convolutionKernel,hp,hz,ht,ite_true,true_and,hy]
  split
  · rw [hs, show (T:ℝ) - (z.1 + ((T:ℝ) - q.1.val)) = q.1.val - z.1 by ring,
      show 0 - (z.2 + -q.2) = q.2 - z.2 by ring, mul_left_comm, ← Real.exp_add,
      show a * q.2 + a * (z.2 + -q.2) = a*z.2 by ring]
  · simp
end SheTheorem.Picard
