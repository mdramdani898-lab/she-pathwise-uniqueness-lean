module
public import SheTheorem.PastFactorization
public import SheTheorem.WeakExistence.WeakCopy

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
noncomputable section
namespace SheTheorem.JointLaw.Twins
open Picard

section
variable {Z A B U : Type*} [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace U]

theorem transport {μ : Measure Z} [IsProbabilityMeasure μ]
    {ν : Measure U} [IsProbabilityMeasure ν] {g : Z → U} (mg : Measurable g)
    (e : μ.map g = ν) {x : U → A} {y : U → B} (mx : Measurable x) (my : Measurable y) :
    IndepFun (x ∘ g) (y ∘ g) μ ↔ IndepFun x y ν := by
  subst ν
  rw [indepFun_iff_map_prod_eq_prod_map_map (mx.comp mg).aemeasurable (my.comp mg).aemeasurable,
    indepFun_iff_map_prod_eq_prod_map_map mx.aemeasurable my.aemeasurable,
    Measure.map_map (mx.prodMk my) mg,Measure.map_map mx mg,Measure.map_map my mg]
  rfl

/-- Change the conditioning variable by an injective measurable encoding with a decoder. -/
theorem base_map (μ : Measure Z) [IsProbabilityMeasure μ] (K : Kernel Z U) [IsMarkovKernel K]
    {g : Z → A} {d : A → Z} (mg : Measurable g) (md : Measurable d)
    (e : ∀ z, d (g z) = z) :
    (μ ⊗ₘ K).map (Prod.map g id) = μ.map g ⊗ₘ K.comap d md := by
  have h := mg.prodMap (measurable_id (α := U))
  ext S hS
  rw [Measure.map_apply h hS,Measure.compProd_apply (h hS),Measure.compProd_apply hS,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hS) mg]
  apply lintegral_congr
  intro z
  rw [Kernel.comap_apply,e]
  rfl
end

abbrev Base := NoisePaths × NoisePaths
abbrev One := NoisePaths × FieldPath
abbrev Two := NoisePaths × (FieldPath × FieldPath)

def splitAtTime (s : ℝ≥0) (z : NoisePaths) : Base := (pastN s z,after s z)
def merge (p : Base) : NoisePaths := p.1 + p.2

theorem split_meas (s : ℝ≥0) : Measurable (splitAtTime s) :=
  (continuous_pastN s).measurable.prodMk (after_cont s).measurable

theorem merge_meas : Measurable merge :=
  (show Continuous merge from continuous_fst.add continuous_snd).measurable

theorem join_split (s : ℝ≥0) (z : NoisePaths) : merge (splitAtTime s z) = z := by
  funext i
  apply ContinuousMap.ext
  intro r
  change z i (min r s) + (z i (max r s) - z i s) = _
  rcases le_total r s with h|h
  · simp [min_eq_left h,max_eq_right h]
  simp [min_eq_right h,max_eq_left h]

def prefixPath (s : ℝ≥0) (p : FieldPath) : FieldPath :=
  ⟨fun t => p (min t s),p.continuous.comp (continuous_id'.min continuous_const)⟩

theorem prefix_meas (s : ℝ≥0) : Measurable (prefixPath s) := by
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_fst.eval (continuous_snd.min continuous_const)

def pairPast (s : ℝ≥0) (z : Two) : Two :=
  (pastN s z.1,prefixPath s z.2.1,prefixPath s z.2.2)

theorem pairPast_meas (s : ℝ≥0) : Measurable (pairPast s) :=
  ((continuous_pastN s).measurable.comp measurable_fst).prodMk
    (((prefix_meas s).comp measurable_snd.fst).prodMk ((prefix_meas s).comp measurable_snd.snd))

def Single (ν : Measure One) := ∀ s, IndepFun
  (fun p : One => (pastN s p.1,prefixPath s p.2)) (fun p => after s p.1) ν

variable (μ : Measure NoisePaths) [IsProbabilityMeasure μ]
  (K : Kernel NoisePaths FieldPath) [IsMarkovKernel K]

theorem split_indep (h : Single (μ ⊗ₘ K)) (s : ℝ≥0) :
    IndepFun (fun q : Base × FieldPath => (q.1.1, prefixPath s q.2)) (fun q => q.1.2)
      (μ.map (splitAtTime s) ⊗ₘ K.comap merge merge_meas) := by
  have : IsProbabilityMeasure (μ.map (splitAtTime s)) := ⟨by simp [Measure.map_apply (split_meas s)]⟩
  exact (transport ((split_meas s).prodMap measurable_id)
    (base_map μ K (split_meas s) merge_meas (join_split s))
    (measurable_fst.fst.prodMk ((prefix_meas s).comp measurable_snd)) measurable_fst.snd).mp (h s)

theorem pair_indep (h : Single (μ ⊗ₘ K)) (s : ℝ≥0) :
    IndepFun (pairPast s) (fun p : Two => after s p.1) (μ ⊗ₘ (K ×ₖ K)) := by
  have : IsProbabilityMeasure (μ.map (splitAtTime s)) :=
    ⟨by simp [Measure.map_apply (split_meas s)]⟩
  have e := base_map μ (K ×ₖ K) (split_meas s) merge_meas (join_split s)
  rw [Kernel.comap_prod] at e
  exact (transport ((split_meas s).prodMap measurable_id) e
    (measurable_fst.fst.prodMk (((prefix_meas s).comp measurable_snd.fst).prodMk
      ((prefix_meas s).comp measurable_snd.snd))) measurable_fst.snd).mpr
    (indepFun_copies_of_indepFun _ _ (prefix_meas s) (split_indep μ K h s))

end SheTheorem.JointLaw.Twins
