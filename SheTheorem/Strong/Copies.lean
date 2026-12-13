module
public import SheTheorem.Strong.Filtration

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
noncomputable section
namespace SheTheorem.JointLaw.Twins
open Picard

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F}

variable [F.IsComplete P]
    {Ξ : Type*} [m' : MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 m'} {U : WhiteNoise Q G} {X : Ξ → State}
    {b σ : Coefficient} {f : CTem}

def law (Q : Measure Ξ) (X : Ξ → State) := Q.map (Prod.swap ∘ X)

omit [IsProbabilityMeasure Q] [F.IsComplete P] in
theorem base_law (hx : Measurable X) (hn : SameNoise W Q (fun ω => (X ω).2)) :
    (law Q X).fst = P.map (code W) := by
  rw [law,Measure.fst,Measure.map_map measurable_fst (measurable_swap.comp hx)]
  exact hn

theorem law_single (hx : Measurable X) (hi : Compatible Q X) : Single (law Q X) := by
  intro s
  have hm := measurable_swap.comp hx
  have : IsProbabilityMeasure (law Q X) := ⟨by simp [law,Measure.map_apply hm]⟩
  have hp : Measurable (fun p : One => (pastN s p.1,prefixPath s p.2)) :=
    ((continuous_pastN s).measurable.comp measurable_fst).prodMk ((prefix_meas s).comp measurable_snd)
  exact (transport hm (show Q.map _ = law Q X from rfl) hp
    ((after_cont s).measurable.comp measurable_fst)).mp
      ((hi s).comp measurable_swap measurable_id)

variable {Δ : Type*} [m'' : MeasurableSpace Δ] {R : Measure Δ} [IsProbabilityMeasure R]
    {H : Filtration ℝ≥0 m''} {V : WhiteNoise R H}

omit [F.IsComplete P] in
/-- Joint law of every countable family of observations, including the
solution path. The decoder and all exceptional sets are explicit. -/
theorem decoded_copy (hx : Measurable X)
    (he : ∀ A ω, U.value A ω = decode W A (X ω).2)
    (hy : PredictableField G (readPath (fun ω => (X ω).1)))
    {Y : Δ → FieldPath} {Z : Δ → NoisePaths} (mz : Measurable Z)
    (hp : PredictableField H (readPath Y))
    (hl : R.map (fun ω => (Z ω,Y ω)) = law Q X)
    (hv : ∀ A, V.value A =ᵐ[R] decode W A ∘ Z) :
    Copy U (fun ω => (X ω).1) V Y := by
  refine ⟨hy,hp,fun A => ?_⟩
  let g (z : One) := (z.2,fun i => decode W (A i) z.1)
  have mg : Measurable g := measurable_snd.prodMk (Measurable.of_eval fun i =>
    (decode_measurable W (A i)).comp measurable_fst)
  calc
    _ = (law Q X).map g := by
      rw [law,Measure.map_map mg (measurable_swap.comp hx)]
      apply Measure.map_congr
      exact ae_of_all _ fun ω => Prod.ext rfl (funext fun i => he (A i) ω)
    _ = _ := by
      rw [← hl,Measure.map_map mg (mz.prodMk (measurable_path hp))]
      symm
      apply Measure.map_congr
      filter_upwards [ae_all_iff.mpr fun i => hv (A i)] with ω hw
      exact Prod.ext rfl (funext hw)

variable (μ : Measure NoisePaths) [IsProbabilityMeasure μ]
    (K : Kernel NoisePaths FieldPath) [IsMarkovKernel K]

theorem left_law :
    (μ ⊗ₘ (K ×ₖ K)).map (fun p : Two => (p.1,p.2.1)) = μ ⊗ₘ K := by
  change (μ ⊗ₘ (K ×ₖ K)).map (Prod.map id Prod.fst) = _
  rw [← Measure.compProd_map measurable_fst,← Kernel.fst_eq,Kernel.fst_prod]

theorem right_law :
    (μ ⊗ₘ (K ×ₖ K)).map (fun p : Two => (p.1,p.2.2)) = μ ⊗ₘ K := by
  change (μ ⊗ₘ (K ×ₖ K)).map (Prod.map id Prod.snd) = _
  rw [← Measure.compProd_map measurable_snd,← Kernel.snd_eq,Kernel.snd_prod]

variable [G.IsRightContinuous] [G.IsComplete Q]

/-- On any realization of the conditional product, reconstruct the common
noise in the usual joint history, then transfer the actual local integrals. -/
theorem copies [R.IsComplete] {D : Δ → Two} (md : Measurable D)
    (hD : R.map D = μ ⊗ₘ (K ×ₖ K)) (hx : Measurable X)
    (hn : SameNoise W Q (fun ω => (X ω).2)) (hi : Compatible Q X)
    (he : ∀ A ω, U.value A ω = decode W A (X ω).2)
    (hl : μ ⊗ₘ K = law Q X)
    (hb : BorelCoefficients b σ) (h : ConditionH b σ)
    (hw : WeakSolution U b σ f (readPath (fun ω => (X ω).1))) :
    ∃ V : WhiteNoise R (filtration R md),
      WeakSolution V b σ f (readPath (fun ω => (D ω).2.1)) ∧
      WeakSolution V b σ f (readPath (fun ω => (D ω).2.2)) := by
  have hs : Single (μ ⊗ₘ K) := hl.symm ▸ law_single hx hi
  have hj : Both R D := fun s => (transport md hD (pairPast_meas s)
    ((after_cont s).measurable.comp measurable_fst)).mpr (pair_indep μ K hs s)
  have hn' : SameNoise W R (fun ω => (D ω).1) := by
    change R.map (Prod.fst ∘ D) = _
    rw [← Measure.map_map measurable_fst md,hD,← Measure.fst,Measure.fst_compProd]
    have e := congrArg Measure.fst hl
    rw [Measure.fst_compProd] at e
    exact e.trans (base_law hx hn)
  let V := noise md hn' hj
  have hp := predictable (P := R) md (fun z => z.2.1) measurable_snd.fst
    (fun z s => congrArg z.2.1 (min_self s))
  have hp' := predictable (P := R) md (fun z => z.2.2) measurable_snd.snd
    (fun z s => congrArg z.2.2 (min_self s))
  have hV : ∀ A, V.value A =ᵐ[R] decode W A ∘ (Prod.fst ∘ D) := fun _ => .rfl
  refine ⟨V,?_,?_⟩
  · have ha := (Measure.map_map (measurable_fst.prodMk measurable_snd.fst) md).symm.trans
      ((congrArg (Measure.map (fun p : Two => (p.1,p.2.1))) hD).trans ((left_law μ K).trans hl))
    exact (decoded_copy hx he hw.predictable md.fst hp ha hV).weak hb.1 hb.2 h hw
  have ha := (Measure.map_map (measurable_fst.prodMk measurable_snd.snd) md).symm.trans
    ((congrArg (Measure.map (fun p : Two => (p.1,p.2.2))) hD).trans ((right_law μ K).trans hl))
  exact (decoded_copy hx he hw.predictable md.fst hp' ha hV).weak hb.1 hb.2 h hw

end SheTheorem.JointLaw.Twins
