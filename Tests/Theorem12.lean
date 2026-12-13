import SheTheorem
import Lean.Util.CollectAxioms

open MeasureTheory SheTheorem Set
open scoped NNReal

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)
    {b σ : Coefficient}

-- The exponent precedes every time horizon. Both coefficients may have either sign.
-- The two conclusions are expanded to expose the original solution quantifiers.
example (hb : Measurable b) (hs : Measurable σ)
    (h : ∃ γ ∈ Icc (3/4:ℝ) 1, ∀ T : ℝ≥0, ∃ C L K a m₀ : ℝ≥0,
      (∀ t ≤ T, ∀ x z, |b (t,x,z)| + |σ (t,x,z)| ≤ C * (1 + |z|)) ∧
      (∀ t ≤ T, ∀ x z w, |b (t,x,z) - b (t,x,w)| ≤ L * |z-w|) ∧
      (∀ t ≤ T, ∀ x z w, |z-w| ≤ 1 →
        |σ (t,x,z) - σ (t,x,w)| ≤
          K * Real.exp (a * |x|) * (1 + |z| + |w|)^(m₀:ℝ) * |z-w|^γ)) :
    ∀ f : CTem, (∃ u : SolutionField Ω, StrongSolution W b σ f u) ∧
      ∀ u v : SolutionField Ω, WeakSolution W b σ f u → WeakSolution W b σ f v →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ x : ℝ, u t ω x = v t ω x := by
  obtain ⟨γ,hγ,h⟩ := h
  have hc : ConditionH b σ := by
    refine ⟨γ,hγ,fun T => ?_⟩
    obtain ⟨C,L,K,a,m₀,hg,hd,hh⟩ := h T
    exact ⟨C,L,K,a,m₀,hg,hd,hh⟩
  exact fun f => theorem_1_2 W ⟨hb,hs⟩ hc f

-- The critical endpoint uses the given noise itself. For each test one
-- event of probability one suffices for every real nonnegative time.
example (hb : BorelCoefficients b σ) (h : ConditionHAt b σ (3/4)) (f : CTem) :
    ∃ u : SolutionField Ω, ∃ hw : WeakSolution W b σ f u,
      (∀ t x, Measurable[W.naturalFiltration t] (fun ω => u t ω x)) ∧
      PredictableField F u ∧
      (∀ᵐ ω ∂P, ∃ v : ℝ≥0 → CTem, Continuous v ∧ ∀ t x, u t ω x = v t x) ∧
      (∀ᵐ ω ∂P, ∀ x, u 0 ω x = f x) ∧
      ∀ ψ : SmoothTest, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        spacePair (u t ω) ψ.val = spacePair f ψ.val + driftIntegral b u ψ ω t +
          localIntegral W (hw.domain ψ).predictable (hw.domain ψ).localL2 t ω := by
  obtain ⟨u,hu⟩ := (theorem_1_2 W hb ⟨_,h⟩ f).1
  exact ⟨u,hu.toWeakSolution,fun t x => hu.adapted x t,hu.predictable,hu.paths,
    hu.initial,hu.equation⟩

#check SheTheorem.theorem_1_2
#print axioms SheTheorem.map_pair_eq_of_common_approximants
#print axioms SheTheorem.past_kernel_of_indepFun
#print axioms SheTheorem.indepFun_copies_of_indepFun
#print axioms SheTheorem.exists_measurable_graph_of_compProd_diagonal
#print axioms SheTheorem.JointLaw.Copy.walsh
#print axioms SheTheorem.JointLaw.Copy.local_law
#print axioms SheTheorem.JointLaw.Copy.test_law
#print axioms SheTheorem.JointLaw.Copy.weak
#print axioms SheTheorem.JointLaw.natural_eq_code
#print axioms SheTheorem.JointLaw.coupled_noise_decoded
#print axioms SheTheorem.JointLaw.weak_existence_coded
#print axioms SheTheorem.JointLaw.weak_existence
#print axioms SheTheorem.JointLaw.Twins.transport
#print axioms SheTheorem.JointLaw.Twins.base_map
#print axioms SheTheorem.JointLaw.Twins.split_meas
#print axioms SheTheorem.JointLaw.Twins.merge_meas
#print axioms SheTheorem.JointLaw.Twins.join_split
#print axioms SheTheorem.JointLaw.Twins.prefix_meas
#print axioms SheTheorem.JointLaw.Twins.pairPast_meas
#print axioms SheTheorem.JointLaw.Twins.split_indep
#print axioms SheTheorem.JointLaw.Twins.pair_indep
#print axioms SheTheorem.JointLaw.Twins.past_measurable
#print axioms SheTheorem.JointLaw.Twins.usual_indep
#print axioms SheTheorem.JointLaw.Twins.predictable
#print axioms SheTheorem.JointLaw.Twins.noise
#print axioms SheTheorem.JointLaw.Twins.base_law
#print axioms SheTheorem.JointLaw.Twins.law_single
#print axioms SheTheorem.JointLaw.Twins.decoded_copy
#print axioms SheTheorem.JointLaw.Twins.left_law
#print axioms SheTheorem.JointLaw.Twins.right_law
#print axioms SheTheorem.JointLaw.Twins.copies
#print axioms SheTheorem.JointLaw.Twins.diagonal
#print axioms SheTheorem.JointLaw.Twins.graph
#print axioms SheTheorem.JointLaw.Twins.prefix_selector
#print axioms SheTheorem.JointLaw.Twins.eval_meas
#print axioms SheTheorem.JointLaw.Twins.selector_coord
#print axioms SheTheorem.JointLaw.Twins.selector_predictable
#print axioms SheTheorem.JointLaw.Twins.strong_of_coded
#print axioms SheTheorem.pathwise_unique
#print axioms SheTheorem.strong_existence
#print axioms SheTheorem.theorem_1_2

-- Name quotations check that each declaration exists before traversing its dependencies.
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations := [
    ``SheTheorem.map_pair_eq_of_common_approximants,
    ``SheTheorem.past_kernel_of_indepFun,
    ``SheTheorem.indepFun_copies_of_indepFun,
    ``SheTheorem.exists_measurable_graph_of_compProd_diagonal,
    ``SheTheorem.JointLaw.Copy.walsh,
    ``SheTheorem.JointLaw.Copy.local_law,
    ``SheTheorem.JointLaw.Copy.test_law,
    ``SheTheorem.JointLaw.Copy.weak,
    ``SheTheorem.JointLaw.natural_eq_code,
    ``SheTheorem.JointLaw.coupled_noise_decoded,
    ``SheTheorem.JointLaw.weak_existence_coded,
    ``SheTheorem.JointLaw.weak_existence,
    ``SheTheorem.JointLaw.Twins.transport,
    ``SheTheorem.JointLaw.Twins.base_map,
    ``SheTheorem.JointLaw.Twins.split_meas,
    ``SheTheorem.JointLaw.Twins.merge_meas,
    ``SheTheorem.JointLaw.Twins.join_split,
    ``SheTheorem.JointLaw.Twins.prefix_meas,
    ``SheTheorem.JointLaw.Twins.pairPast_meas,
    ``SheTheorem.JointLaw.Twins.split_indep,
    ``SheTheorem.JointLaw.Twins.pair_indep,
    ``SheTheorem.JointLaw.Twins.past_measurable,
    ``SheTheorem.JointLaw.Twins.usual_indep,
    ``SheTheorem.JointLaw.Twins.predictable,
    ``SheTheorem.JointLaw.Twins.noise,
    ``SheTheorem.JointLaw.Twins.base_law,
    ``SheTheorem.JointLaw.Twins.law_single,
    ``SheTheorem.JointLaw.Twins.decoded_copy,
    ``SheTheorem.JointLaw.Twins.left_law,
    ``SheTheorem.JointLaw.Twins.right_law,
    ``SheTheorem.JointLaw.Twins.copies,
    ``SheTheorem.JointLaw.Twins.diagonal,
    ``SheTheorem.JointLaw.Twins.graph,
    ``SheTheorem.JointLaw.Twins.prefix_selector,
    ``SheTheorem.JointLaw.Twins.eval_meas,
    ``SheTheorem.JointLaw.Twins.selector_coord,
    ``SheTheorem.JointLaw.Twins.selector_predictable,
    ``SheTheorem.JointLaw.Twins.strong_of_coded,
    ``SheTheorem.pathwise_unique,
    ``SheTheorem.strong_existence,
    ``SheTheorem.theorem_1_2]
  let mut used : List Lean.Name := []
  for decl in declarations do
    for ax in (← Lean.collectAxioms decl) do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
      unless used.contains ax do
        used := ax :: used
  Lean.logInfo m!"Audited {declarations.length} declarations, {used.length} distinct axioms: {used}"
