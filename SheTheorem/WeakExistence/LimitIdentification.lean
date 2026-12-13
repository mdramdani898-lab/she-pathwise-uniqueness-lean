module
public import SheTheorem.WeakExistence.UsualTests

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw
open Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {Y : Ω → FieldPath}


open scoped BoundedContinuousFunction
variable {X : Ω → State} {Z : Ω → ℝ}

variable [P.IsComplete] (hx : Measurable X) (N : WhiteNoise P (usual P hx))
    {M I : Ω → ℝ} {H : SolutionField Ω} {T : ℝ≥0}

/-- The discrepancy vanishes against every past L² multiplier once it
vanishes against continuous bounded functions of the stopped pair. -/
theorem extend_mixed (hm : MemLp M 2 P) (hi : MemLp I 2 P) (hmix : Mixed N H T I)
    (he : ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ (D : SpatialCell) (g : State →ᵇ ℝ),
      (∫ ω, g (past s (X ω)) * (M ω * N.value (D.rectangle s t) ω) ∂P) =
      ∫ ω, g (past s (X ω)) * (I ω * N.value (D.rectangle s t) ω) ∂P) :
    Mixed N H T M := by
  intro s t hst htT D η ha hη
  let Z := M - I
  have hz : MemLp Z 2 P := hm.sub hi
  have hu : ∀ A, MeasurableSet[usual P hx s] A →
      (∫ ω in A, Z ω * N.value (D.rectangle s t) ω ∂P) = 0 := by
    intro A hA
    apply usual_zero hx N hz hst D _ hA
    intro r _ hrt g
    let U := N.value (D.rectangle r t)
    have hu := (N.secondMoment (D.rectangle r t)).1
    have integr {V : Ω → ℝ} (hv : MemLp V 2 P) :
        Integrable (fun ω => g (past r (X ω)) * (V ω * U ω)) P :=
      (hv.integrable_mul hu).bdd_mul
        ((g.continuous.comp (continuous_past r)).measurable.comp hx).aestronglyMeasurable
        (ae_of_all _ fun _ => g.norm_coe_le_norm _)
    simp only [Z,Pi.sub_apply,sub_mul,mul_sub]
    rw [integral_sub (integr hm) (integr hi),he r t hrt htT D g,sub_self]
  have hblock := (blockIntegral_isometry N D hst ha hη).1
  have hzero : (∫ ω, Z ω * blockIntegral N D s t η ω ∂P) = 0 := by
    have eq : η * (Z * N.value (D.rectangle s t)) = Z * blockIntegral N D s t η := by
      funext ω
      simp only [Pi.mul_apply,blockIntegral]
      ring
    have hz' := multiply_zero ((usual P hx).le s)
      (hz.integrable_mul (N.secondMoment (D.rectangle s t)).1) hu ha
      (by rw [eq]; exact hz.integrable_mul hblock)
    change (∫ ω, (η * (Z * N.value (D.rectangle s t))) ω ∂P) = 0 at hz'
    rw [eq] at hz'
    exact hz'
  have ha' : Integrable (fun ω => M ω * blockIntegral N D s t η ω) P := hm.integrable_mul hblock
  have hb' : Integrable (fun ω => I ω * blockIntegral N D s t η ω) P := hi.integrable_mul hblock
  simp only [Z,Pi.sub_apply,sub_mul,integral_sub ha' hb'] at hzero
  exact (sub_eq_zero.mp hzero).trans (hmix s t hst htT D η ha hη)

namespace Coupling
variable {b σ : Coefficient} {φ : StateMollifier} {f : CTem} {γ : ℝ}

omit [P.IsComplete] in
theorem mixed_of_past (c : Coupling W b σ φ f) (h : ConditionHAt b σ γ)
    (hb : Measurable b) (hs : Measurable σ) (ψ : SmoothTest) (T : ℝ≥0)
    (he : ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ (D : SpatialCell) (g : State →ᵇ ℝ),
      (∫ u, (g (past s (c.limit u)) * residual b f ψ T (c.target u)) *
        c.noise.value (D.rectangle s t) u ∂sample) =
      ∫ u, g (past s (c.limit u)) * cross σ ψ (cellProbe D s t) (c.target u) T ∂sample) :
    Mixed c.noise (testedDiffusion σ (readPath c.target) ψ) T (residual b f ψ T ∘ c.target) := by
  have hp := c.predictable.testedDiffusion hs ψ
  have hf := c.final_mem h hs ψ T
  let J := predictableIntegral c.noise (hp.timeWindow 0 T) hf
  have hi := mixed_integral c.noise hp hf
  apply extend_mixed c.ml c.noise (c.residual_L2 h hb hs ψ T).1 (Lp.memLp J) hi
  intro s t hst htT D g
  let η := g ∘ (past s ∘ c.limit)
  have ha : Measurable[usual sample c.ml s] η :=
    g.continuous.measurable.comp (history_meas (P:=sample) c.ml s)
  have hm : MemLp η 2 sample :=
    (memLp_const ‖g‖).mono' (ha.mono ((usual sample c.ml).le s) le_rfl).aestronglyMeasurable
      (ae_of_all _ fun _ => g.norm_coe_le_norm _)
  refine Eq.trans ?_ ((he s t hst htT D g).trans ((density_cross hst D ha hm ψ hf).symm.trans
    ((hi s t hst htT D η ha hm).symm.trans ?_)))
  · simp only [Function.comp_apply,mul_assoc]
  · apply integral_congr_ae
    filter_upwards [] with u
    simp only [η,J,Function.comp_apply,blockIntegral]
    ring

omit [P.IsComplete] in
/-- Reduction to the test equation on the original regularized solutions.
The full usual filtration and the all-times quantifier on the limiting
space are conclusions. -/
theorem weak_of_source [F.IsRightContinuous] [F.IsComplete P]
    (c : Coupling W b σ φ f) (h : ConditionHAt b σ γ)
    (hb : Measurable b) (hs : Measurable σ)
    (hw : ∀ n, WeakSolution W b (regularizeState φ σ (c.index n)) f
      (readPath (c.source (c.index n)))) :
    WeakSolution c.noise b σ f (readPath c.target) :=
  c.weak_of_tests h hb hs (c.pure_of_source h hb hs hw)
    fun ψ T => c.mixed_of_past h hb hs ψ T
      fun _ _ hst htT => c.past_of_source h hb hs hw ψ hst htT

open Moments
omit [P.IsComplete] in
theorem source_mem (c : Coupling W b σ φ f) (h : ConditionHAt b σ γ) (hs : Measurable σ)
    (n : ℕ) (ψ : SmoothTest) (T : ℝ≥0) :
    MemLp (zeroExtendField (timeWindow 0 T (testedDiffusion
      (regularizeState φ σ (c.index n)) (readPath (c.source (c.index n))) ψ)))
      2 (volume.prod (P.prod volume)) := by
  have hc := condition_regularized h hs φ (Nat.succ_pos (c.k n))
  have hm := measurable_regularizeState φ hs (c.index n)
  obtain ⟨D,_,hD⟩ := (c.family T).bounds ⟨1,zero_lt_one⟩
  obtain ⟨C,L,K,a,r,hT⟩ := h.2 T
  apply window_mem (a:=0) (T:=T) (P:=P) ((c.copy n).src.testedDiffusion hm ψ)
    (testedDiffusion_localL2 hc (path_tempered P (c.source (c.index n))) ψ T)
  exact (energy_five (measurable_path (c.copy n).src) (hD _ (Nat.succ_pos _)).1 hm
    (fun _ ht => hT.regularized_growth φ hs (Nat.succ_pos (c.k n)) ht) hc ψ).1

omit [P.IsComplete] in
/-- It suffices to derive a fixed-time L² test identity from each original
mild equation. All domains, initial values, transfer and limiting steps
are supplied here. -/
theorem weak_of_source_window [F.IsRightContinuous] [F.IsComplete P]
    (c : Coupling W b σ φ f) (h : ConditionHAt b σ γ)
    (hb : Measurable b) (hs : Measurable σ)
    (he : ∀ n ψ T, (residual b f ψ T ∘ c.source (c.index n)) =ᵐ[P]
      (predictableIntegral W
        (((c.copy n).src.testedDiffusion (measurable_regularizeState φ hs _) ψ).timeWindow 0 T)
        (c.source_mem h hs n ψ T) : Ω → ℝ)) :
    WeakSolution c.noise b σ f (readPath c.target) := by
  apply c.weak_of_source h hb hs
  intro n
  have hc := condition_regularized h hs φ (Nat.succ_pos (c.k n))
  have hm := measurable_regularizeState φ hs (c.index n)
  apply weak_of_fixed hb hm hc (c.copy n).src
    (ae_of_all _ fun ω => CTem.ext ((c.family 0).start _ (Nat.succ_pos _) ω))
  intro ψ T
  exact (he n ψ T).trans (local_window W ((c.copy n).src.testedDiffusion hm ψ)
    (c.source_mem h hs n ψ T) (testedDiffusion_localL2 hc (path_tempered P (c.source (c.index n))) ψ)).symm

end Coupling
end SheTheorem.JointLaw
