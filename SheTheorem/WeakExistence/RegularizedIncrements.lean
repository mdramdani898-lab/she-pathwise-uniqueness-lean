module
public import SheTheorem.WeakExistence.DriftStrip

@[expose] public section
open MeasureTheory Set Real Filter SheTheorem.Moments
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {T : ℝ≥0} {p q : Site T} {μ D j : ℝ}
    {B S : Source T} {W : WhiteNoise P F} {α : PositiveExponent} {f : CTem}
    {U : space P F 2 T 0 α.val}

def remainder (f : CTem) (U : space P F 2 T 0 α.val) (q : Site T) (ω : Ω) :=
  rep U q.1 ω q.2 - initial f q.1 q.2

def incrementCost (μ : ℝ) (T : ℝ≥0) := driftCost μ T + noiseCost μ T

/-- Equation (37) with p = 10 for the actual solution minus its heat orbit.
Only two deterministic observation events are intersected. -/
theorem Mild.strip (hu : Mild B S W α f U) (hb : TenBound P T 0 μ D (B.field U))
    (hs : TenBound P T 0 μ D (S.field U)) (hμ : 0 ≤ μ)
    (hp : p.2 ∈ Icc j (j+1)) (hq : q.2 ∈ Icc j (j+1)) :
    let Y ω := remainder f U q ω - remainder f U p ω
    MemLp Y 10 P ∧ lpNorm Y 10 P ≤ incrementCost μ T * D * exp (μ*|j|) * modulus q p := by
  let A ω := B.driftAt U q ω - B.driftAt U p ω
  let N ω := S.Y U W α.property.le q ω - S.Y U W α.property.le p ω
  obtain ⟨ha,he⟩ := B.drift_strip U α.property.le hb hμ hp hq
  obtain ⟨hn,hl⟩ := S.noise_strip U W α.property.le hs hμ hp hq
  have eq : (fun ω => remainder f U q ω - remainder f U p ω) =ᵐ[P] A + N := by
    filter_upwards [hu q,hu p] with ω h1 h2
    simp only [remainder,h1,h2,Pi.add_apply,A,N,Source.driftAt]
    ring
  refine ⟨(ha.add hn).ae_eq eq.symm,?_⟩
  rw [norm_congr eq]
  refine (lpNorm_add_le (f := A) (g := N) ha (by norm_num)).trans ((add_le_add he hl).trans_eq ?_)
  unfold incrementCost
  ring

/-- One finite-horizon family, selected before the spatial weight.
The bounds on the sources use their common growth constant only. -/
theorem regularized_ten_and_increments (W : WhiteNoise P F) (α : PositiveExponent)
    {b σ : Coefficient} {γ : ℝ} {C L K a d : ℝ≥0}
    (h : HorizonBounds b σ γ T C L K a d) (hb : Measurable b) (hσ : Measurable σ)
    (φ : StateMollifier) (f : CTem) :
    ∃ V : ℕ → space P F 2 T 0 α.val,
      (∀ n : ℕ, ∀ hn : 0 < n,
        Mild (drift h hb) (diffusion h hσ φ hn) W α f (V n) ∧
        PredictableField F (rep (V n)) ∧
        ∀ x, (fun ω => rep (V n) 0 ω x) =ᵐ[P] fun _ => f x) ∧
      ∀ β : PositiveExponent, ∃ M : ℝ, ∀ n : ℕ, 0 < n →
        TenBound P T 0 β.val M (rep (V n)) ∧
        ∀ (j : ℝ) (p q : Site T), p.2 ∈ Icc j (j+1) → q.2 ∈ Icc j (j+1) →
        let Y ω := remainder f (V n) q ω - remainder f (V n) p ω
        MemLp Y 10 P ∧ lpNorm Y 10 P ≤
          incrementCost β.val T * (C * (2+M)) * exp (β.val*|j|) * modulus q p := by
  obtain ⟨V,hv,he⟩ := regularized_family_ten W h hb hσ φ f α
  refine ⟨V,fun n hn => ⟨hv n hn,predictable_rep _,mild_initial _ _ W α (hv n hn)⟩,fun β => ?_⟩
  obtain ⟨M,hm⟩ := he β
  refine ⟨M,fun n hn => ⟨hm n hn,fun j p q hp hq => ?_⟩⟩
  have hz := (hm n hn).growth le_rfl β.property.le
  exact (hv n hn).strip (hz (drift h hb)) (hz (diffusion h hσ φ hn)) β.property.le hp hq

end SheTheorem.Picard
