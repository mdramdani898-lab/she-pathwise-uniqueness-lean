module
public import SheTheorem.TestMesh
public import SheTheorem.PredictableRead
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section
open Topology Filter MeasureTheory Set Real
open scoped NNReal
noncomputable section
namespace SheTheorem

/-- A common compact support in space. Time data may be extended constantly
outside [0,T], since the derivative identity is used only in the interior. -/
structure MovingTest (T : ℝ≥0) where
  slice : ℝ → SmoothTest
  dt : ℝ → ℝ → ℝ
  K : Set ℝ
  compact : IsCompact K
  cont : Continuous (fun p : ℝ × ℝ => slice p.1 p.2)
  cont₂ : Continuous (fun p : ℝ × ℝ => (slice p.1).second p.2)
  cont_t : Continuous (Function.uncurry dt)
  off : ∀ q x, x ∉ K → slice q x = 0 ∧ (slice q).second x = 0 ∧ dt q x = 0
  deriv : ∀ x q, q ∈ Ioo 0 (T:ℝ) → HasDerivAt (fun z => slice z x) (dt q x) q

namespace MovingTest
variable {T : ℝ≥0} (η : MovingTest T)

theorem cutoff : ∃ χ : SmoothTest, ∀ x ∈ η.K, χ x = 1 := by
  obtain ⟨r,hr,hs⟩ := η.compact.isBounded.subset_closedBall_lt 0 0
  let χ : ContDiffBump (0 : ℝ) := ⟨r,r+1,hr,by linarith⟩
  exact ⟨⟨χ,χ.contDiff,χ.hasCompactSupport⟩,fun x hx => χ.one_of_mem_closedBall (hs hx)⟩

/-- Time derivative contribution on a cell with the spatial path frozen
at its right endpoint. The exchange of integrals is over a compact box. -/
theorem frozen {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    IntegrableOn (fun q => spacePair g (η.dt q)) (Ioc a b) ∧
    (∫ q in Ioc a b, spacePair g (η.dt q)) =
      spacePair g (η.slice b).val - spacePair g (η.slice a).val := by
  let G (q x : ℝ) := g x * η.dt q x
  have hc : Continuous (Function.uncurry G) := (hg.comp continuous_snd).mul η.cont_t
  have he (q : ℝ) : spacePair g (η.dt q) = ∫ x in η.K, G q x := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)).symm
    simp [(η.off q x hx).2.2]
  simp_rw [he]
  have hi : Integrable (Function.uncurry G)
      ((volume.restrict (Ioc a b)).prod (volume.restrict η.K)) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod η.compact)).mono_set
      (prod_mono Ioc_subset_Icc_self Subset.rfl)
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi]
  have hp (q : ℝ) : spacePair g (η.slice q).val = ∫ x in η.K, g x * η.slice q x := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)).symm
    simp [(η.off q x hx).1]
  have hI (q : ℝ) : IntegrableOn (fun x => g x * η.slice q x) η.K := (hg.mul (η.slice q).smooth.continuous).continuousOn.integrableOn_compact
    (μ := volume) η.compact
  rw [hp,hp,← integral_sub (hI b) (hI a)]
  apply integral_congr_ae
  filter_upwards [] with x
  have ht : Continuous (fun q => η.dt q x) := η.cont_t.comp (continuous_id.prodMk continuous_const)
  have hs : Continuous (fun q => η.slice q x) := η.cont.comp (continuous_id.prodMk continuous_const)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hs.continuousOn
    (fun q hq => η.deriv x q ⟨ha.trans_lt hq.1,hq.2.trans_le hb⟩)
    (ht.intervalIntegrable a b)
  rw [intervalIntegral.integral_of_le hab] at h
  unfold G
  rw [integral_const_mul,h,mul_sub]

end MovingTest
end SheTheorem
