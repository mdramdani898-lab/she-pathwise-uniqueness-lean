module
public import SheTheorem.WeakExistence.WalshLaw

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw
open Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {Y : Ω → FieldPath}

variable {Ξ : Type*} [m' : MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 m'} {U : WhiteNoise Q G} {Z : Ξ → FieldPath}

open scoped BoundedContinuousFunction
variable [F.IsRightContinuous] [G.IsRightContinuous] [F.IsComplete P] [G.IsComplete Q]

def stage {B : SolutionField Ω} (W : WhiteNoise P F) (hb : PredictableField F B)
    (t : ℝ≥0) (n : ℕ) :=
  integralUpTo W (hb.stopField (hb.isStoppingTime_energyStop n)) (hb.memLp_energyStop n) t

theorem stage_eventually {B : SolutionField Ω} (W : WhiteNoise P F) (hb : PredictableField F B)
    (hl : LocallySquareIntegrable P B) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, stage W hb t n ω = localIntegral W hb hl t ω := by
  filter_upwards [(hl.isLocalizingSequence hb).tendsto_top,
    ae_all_iff.mpr fun n => (localIntegral_spec W hb hl).1.2 n t] with ω hω he
  filter_upwards [hω.eventually (lt_mem_nhds (WithTop.coe_lt_top t))] with n hn
  exact (he n).symm.trans (stoppedProcess_eq_of_le hn.le)

theorem stage_test {B : SolutionField Ω} (W : WhiteNoise P F) (hb : PredictableField F B)
    (hl : LocallySquareIntegrable P B) (t : ℝ≥0) (my : Measurable Y)
    (g : (FieldPath × ℝ) →ᵇ ℝ) :
    Tendsto (fun n => ∫ z, g z ∂P.map (fun ω => (Y ω,stage W hb t n ω))) atTop
      (𝓝 (∫ z, g z ∂P.map (fun ω => (Y ω,localIntegral W hb hl t ω)))) := by
  have m₁ (n) := my.prodMk (Lp.stronglyMeasurable (stage W hb t n)).measurable
  have ml : Measurable (localIntegral W hb hl t) :=
    ((localIntegral_spec W hb hl).2.2.1 t).measurable.mono (F.le _) le_rfl
  simp_rw [integral_map (m₁ _).aemeasurable g.continuous.measurable.aestronglyMeasurable,
    integral_map (my.prodMk ml).aemeasurable g.continuous.measurable.aestronglyMeasurable]
  apply tendsto_integral_filter_of_norm_le_const
  · exact Eventually.of_forall fun n => (g.continuous.measurable.comp (m₁ n)).aestronglyMeasurable
  · exact ⟨‖g‖,Eventually.of_forall fun n => ae_of_all _ fun ω => g.norm_coe_le_norm _⟩
  filter_upwards [stage_eventually W hb hl t] with ω hω
  exact tendsto_const_nhds.congr' (hω.mono fun n hn => congrArg (fun x => g (Y ω,x)) hn.symm)

/-- Fixed-time joint law of the path and the actual local integral.
The energy stops depend on the canonical integrand, not the realization.
No expected energy bound on the unstopped field is required. -/
theorem Copy.local_law (h : Copy W Y U Z) {H : SolutionField FieldPath}
    (hh : PredictableField pathF H)
    (hy : PredictableField F (pullField Y H)) (hz : PredictableField G (pullField Z H))
    (hl : LocallySquareIntegrable P (pullField Y H))
    (hk : LocallySquareIntegrable Q (pullField Z H)) (t : ℝ≥0) :
    P.map (fun ω => (Y ω,localIntegral W hy hl t ω)) =
    Q.map (fun u => (Z u,localIntegral U hz hk t u)) := by
  have law (n) : P.map (fun ω => (Y ω,stage W hy t n ω)) =
      Q.map (fun u => (Z u,stage U hz t n u)) :=
    h.walsh ((hh.stopField (hh.isStoppingTime_energyStop n)).timeWindow 0 t)
      ((hy.stopField (hy.isStoppingTime_energyStop n)).timeWindow 0 t)
      ((hz.stopField (hz.isStoppingTime_energyStop n)).timeWindow 0 t)
      (timeWindow_memLp (hy.memLp_energyStop n) _ _) (timeWindow_memLp (hz.memLp_energyStop n) _ _)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  have e := stage_test W hy hl t (measurable_path h.src) g
  simp_rw [law] at e
  exact tendsto_nhds_unique e (stage_test U hz hk t (measurable_path h.dst) g)

end SheTheorem.JointLaw
