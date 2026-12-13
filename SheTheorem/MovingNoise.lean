module
public import SheTheorem.MovingTest

@[expose] public section
open Topology Filter MeasureTheory Set Real
open scoped NNReal
noncomputable section
namespace SheTheorem
open TestMesh
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {T : ℝ≥0}


/-- Dominated convergence for Walsh integrals up to a fixed time.
The dominating field is an ordinary product L² function. -/
theorem integralUpTo_dominated (W : WhiteNoise P F)
    {G : ℕ → SolutionField Ω} {H : SolutionField Ω}
    (hg : ∀ i, PredictableField F (G i)) (hh : PredictableField F H)
    (ig : ∀ i, MemLp (zeroExtendField (G i)) 2 ((volume : Measure ℝ).prod (P.prod (volume : Measure ℝ)))) (ih : MemLp (zeroExtendField H) 2 ((volume : Measure ℝ).prod (P.prod (volume : Measure ℝ))))
    {D : ℝ × Ω × ℝ → ℝ} (hd : MemLp D 2 ((volume : Measure ℝ).prod (P.prod (volume : Measure ℝ))))
    (bd : ∀ i, ∀ᵐ p ∂(volume.prod (P.prod volume)), ‖zeroExtendField (G i) p‖ ≤ ‖D p‖)
    (bh : ∀ᵐ p ∂(volume.prod (P.prod volume)), ‖zeroExtendField H p‖ ≤ ‖D p‖)
    (hl : ∀ q ∈ Ioc 0 T, ∀ ω x, Tendsto (fun i => G i q ω x) atTop (𝓝 (H q ω x))) :
    Tendsto (fun i => integralUpTo W (hg i) (ig i) T) atTop
      (𝓝 (integralUpTo W hh ih T)) := by
  let g (i) := zeroExtendField (timeWindow 0 T (G i))
  let h := zeroExtendField (timeWindow 0 T H)
  have hu (i) : MemLp (g i) 2 ((volume : Measure ℝ).prod (P.prod (volume : Measure ℝ))) := timeWindow_memLp (ig i) _ _
  have hv : MemLp h 2 ((volume : Measure ℝ).prod (P.prod (volume : Measure ℝ))) := timeWindow_memLp ih _ _
  have hi := (memLp_two_iff_integrable_sq hd.aestronglyMeasurable).mp hd
  have hs : Tendsto (fun i => ∫ p, (g i p - h p)^2 ∂((volume : Measure ℝ).prod (P.prod (volume : Measure ℝ)))) atTop (𝓝 0) := by
    convert tendsto_integral_of_dominated_convergence (μ := ((volume : Measure ℝ).prod (P.prod (volume : Measure ℝ)))) (f := fun _ => (0 : ℝ))
      (F := fun i p => (g i p - h p)^2) (fun p => 4 * D p ^ 2)
      (fun i => (((hu i).sub hv).aestronglyMeasurable.pow 2)) (hi.const_mul 4) ?_ ?_
      using 1 <;> try simp
    · intro i
      filter_upwards [bd i,bh] with p hbi hbh
      by_cases hp : p.1.toNNReal ∈ Ioc 0 T
      · have he : g i p = zeroExtendField (G i) p := by simp [g,zeroExtendField,timeWindow,hp]
        have he' : h p = zeroExtendField H p := by simp [h,zeroExtendField,timeWindow,hp]
        rw [he,he',← sq_abs,← Real.norm_eq_abs,show 4 * D p ^ 2 = (‖D p‖ + ‖D p‖)^2 by
          rw [Real.norm_eq_abs,← two_mul,mul_pow,sq_abs]; ring]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans
          (add_le_add hbi hbh)) 2
      · simp [g,h,zeroExtendField,timeWindow,hp]; positivity
    · filter_upwards [] with p
      by_cases hp : 0 ≤ p.1 ∧ p.1.toNNReal ∈ Ioc 0 T
      · simp only [g,h,zeroExtendField,timeWindow,ite_eq_left hp.1,ite_eq_left hp.2]
        simpa using ((hl _ hp.2 p.2.1 p.2.2).sub_const (H p.1.toNNReal p.2.1 p.2.2)).pow 2
      · apply tendsto_const_nhds.congr
        intro i
        simp only [g,h,zeroExtendField,timeWindow]
        split_ifs <;> first | solve | simp | grind
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs' := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  simp only [Real.sqrt_zero] at hs'
  apply hs'.congr
  intro i
  have he : ‖(hu i).toLp _ - hv.toLp _‖ ^ 2 = ∫ p, (g i p - h p)^2 ∂((volume : Measure ℝ).prod (P.prod (volume : Measure ℝ))) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← MemLp.toLp_sub]
    apply integral_congr_ae
    filter_upwards [((hu i).sub hv).coeFn_toLp] with p hp
    simp [hp,sq]
  change √(∫ p, (g i p - h p)^2 ∂((volume : Measure ℝ).prod (P.prod (volume : Measure ℝ)))) = _
  rw [← he,Real.sqrt_sq (norm_nonneg _)]
  unfold integralUpTo predictableIntegral
  rw [← map_sub,(closureIntegral W).norm_map]
  rfl

namespace MovingTest
variable (η : MovingTest T) {B : SolutionField Ω}

/-- `none` denotes the actual time and `some i` the left end on mesh i. -/
def sample (T : ℝ≥0) : Option ℕ → ℝ → ℝ
  | none => id
  | some i => left T i

theorem sample_mem (i : Option ℕ) {q : ℝ} (hq : q ∈ Ioc 0 (T:ℝ)) :
    sample T i q ∈ Icc 0 (T:ℝ) := by
  cases i with
  | none => exact Ioc_subset_Icc_self hq
  | some k => exact ⟨(bounds k hq).1,(bounds k hq).2.1.le.trans hq.2⟩

def noise (B : SolutionField Ω) (i : Option ℕ) : SolutionField Ω :=
  timeWindow 0 T (fun q ω x => η.slice (sample T i q) x * B q ω x)

theorem pred (hp : PredictableField F B) (i : Option ℕ) :
    PredictableField F (η.noise B i) := by
  apply PredictableField.timeWindow
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hs : Measurable (sample T i) := by
    cases i with
    | none => exact measurable_id
    | some k => exact measurable_left T k
  exact (η.cont.measurable.comp ((hs.comp (measurable_coe_nnreal_real.comp
    ((Picard.predictable_time (F := F)).comp measurable_fst))).prodMk measurable_snd)).mul hp

theorem noise_limit (B : SolutionField Ω) (q : ℝ≥0) (hq : q ∈ Ioc 0 T) (ω : Ω) (x : ℝ) :
    Tendsto (fun i : ℕ => η.noise B (some i) q ω x) atTop (𝓝 (η.noise B none q ω x)) := by
  simp only [noise,timeWindow,ite_eq_left hq,sample,id_eq]
  have h : Continuous (fun a => η.slice a x) := η.cont.comp (continuous_id.prodMk continuous_const)
  exact (h.continuousAt.tendsto.comp (tendsto_ends (T := T) (q := q) hq).1).mul_const _

omit [IsProbabilityMeasure P] in
theorem dominate {u : SolutionField Ω} {τ : Ω → WithTop ℝ≥0} {σ : Coefficient}
    (h : ∀ χ : SmoothTest, MemLp (zeroExtendField (stopField τ (testedDiffusion σ u χ))) 2 ((volume : Measure ℝ).prod (P.prod (volume : Measure ℝ)))) :
    ∃ D : ℝ × Ω × ℝ → ℝ, MemLp D 2 ((volume : Measure ℝ).prod (P.prod (volume : Measure ℝ))) ∧
      ∀ i p, ‖zeroExtendField (η.noise (stoppedDiffusion τ σ u) i) p‖ ≤ ‖D p‖ := by
  obtain ⟨χ,hχ⟩ := η.cutoff
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := 0) (b := (T:ℝ))).prod η.compact
    ).exists_bound_of_continuousOn η.cont.continuousOn
  refine ⟨_,(h χ).const_mul C,?_⟩
  intro i p
  rw [stop_test]
  simp only [zeroExtendField,noise,timeWindow]
  split_ifs with ha hq
  · by_cases hx : p.2.2 ∈ η.K
    · rw [hχ _ hx,one_mul,norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right ((hC (sample T i p.1.toNNReal,p.2.2) ⟨sample_mem i (T := T) (q := p.1.toNNReal) hq,hx⟩
        ).trans (le_abs_self C)) (norm_nonneg _)
    · rw [(η.off _ _ hx).1,zero_mul,norm_zero]; exact norm_nonneg _
  · rw [norm_zero]; exact norm_nonneg _
  · simp

end MovingTest
end SheTheorem
