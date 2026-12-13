module
public import SheTheorem.Linear.SmoothWalsh
public import SheTheorem.Linear.NoiseVersion

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear.Smooth
open WeightedConvolution HilbertIntegral TestMesh
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {B : SolutionField Ω} {s : ℝ≥0}

theorem at_site (W : WhiteNoise P F) (ε : ℝ≥0) (h : PredictableField F B) (p : sites P B s) :
    integralUpTo W (pred ε (h.heatIntegrand s p.val.1 p.val.2)) (mem ε (h.heatIntegrand s p.val.1 p.val.2) ((heatDomain_iff_memLp h).mp p.property))
      p.val.1 = value W ε (h.heatIntegrand s p.val.1 p.val.2) ((heatDomain_iff_memLp h).mp p.property) := by
  let hf := (heatDomain_iff_memLp h).mp p.property
  have he : timeWindow 0 p.val.1 (heatIntegrand B s p.val.1 p.val.2) =
      heatIntegrand B s p.val.1 p.val.2 := by
    funext t ω y
    by_cases ht : t ∈ Ioc 0 p.val.1
    · simp [timeWindow,ht]
    · have hn : ¬ (0 < t ∧ t < p.val.1) := fun hh => ht ⟨hh.1,hh.2.le⟩
      simp [timeWindow,ht,heatIntegrand,delayedConvolutionKernel,convolutionKernel,hn]
  unfold integralUpTo value predictableIntegral
  apply congrArg (closureIntegral W)
  apply Subtype.ext
  let hu := mem ε (h.heatIntegrand s p.val.1 p.val.2) hf
  apply MemLp.toLp_congr (timeWindow_memLp hu 0 p.val.1) hu
  rw [window,he]

/-- Select a countable family of terminal integrals and read their running
versions at the observation time. No continuity of the convolution in x
or pointwise moment hypothesis on B is used. -/
theorem predictable_sites (W : WhiteNoise P F) (ε : ℝ≥0) (h : PredictableField F B) (s T : ℝ≥0) :
    ∃ V : SolutionField Ω, PredictableField F V ∧
      ∀ p : sites P B s, p.val.1 ∈ Ioc 0 T →
        (value W ε (h.heatIntegrand s p.val.1 p.val.2) ((heatDomain_iff_memLp h).mp p.property) : Ω → ℝ) =ᵐ[P] fun ω => V p.val.1 ω p.val.2 := by
  classical
  cases isEmpty_or_nonempty (sites P B s) with
  | inl =>
    refine ⟨fun _ _ _ => 0,?_,fun p => isEmptyElim p⟩
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact measurable_const
  | inr =>
    obtain ⟨p,k,hk,hd⟩ := dictionary (measurable_site_values W h s)
    let f (u : sites P B s) := pred ε (h.heatIntegrand s u.val.1 u.val.2)
    let i (u : sites P B s) := mem ε (h.heatIntegrand s u.val.1 u.val.2) ((heatDomain_iff_memLp h).mp u.property)
    choose Z hm he using fun j => past_integral W (f (p j)) (i (p j)) T
    let l (n : ℕ) (q : ℝ≥0 × ℝ) := if hq : q ∈ sites P B s then k n ⟨q,hq⟩ else 0
    have hl (n) : Measurable (l n) :=
      (hk n).dite (measurable_const (a := (0:ℕ))) (measurable_sites h s)
    refine ⟨fun q ω x => limsup (fun n => Z (l n (q,x)) q ω) atTop,?_,?_⟩
    · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
      apply Measurable.limsup
      intro n
      have hz : Measurable (fun z : (ℝ≥0 × Ω) × ℕ => Z z.2 z.1.1 z.1.2) :=
        measurable_from_prod_countable_left fun j => hm j
      exact hz.comp (measurable_fst.prodMk ((hl n).comp
        ((Picard.predictable_time.comp measurable_fst).prodMk measurable_snd)))
    intro q hq
    have el (n) : l n q.val = k n q := by simp [l,q.property]
    let V (n : ℕ) := integralUpTo W (f (p (k n q))) (i (p (k n q))) q.val.1
    apply scalar_limit (V := V) (f := fun n => Z (l n q.val) q.val.1)
    · apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ summable_geometric_two
      intro n
      rw [← dist_eq_norm,← at_site W ε h q]
      exact (past_dist W (f _) (f _) (i _) (i _) _).trans
        ((value_dist W ε _ _ _ _).trans (hd n q).le)
    intro n
    rw [el]
    exact he _ _ hq

end SheTheorem.Linear.Smooth
