module
public import SheTheorem.Linear.PointVersion
public import SheTheorem.Linear.PointEnergy

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear.Point
open WeightedConvolution HilbertIntegral

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t r q : ℝ≥0} {a δ : ℝ}
    {W : WhiteNoise P F} {ε : ℝ≥0} {u : Lp ℝ 2 P} {v : FieldL2 P}
    (D : Data P F s t a) (Y : Trial P F s t a)


variable (W : WhiteNoise P F) (ε : ℝ≥0) (hd : 0 < δ) (x : ℝ)

/-- Scalar semimartingale data on the closed block. Modification is at each fixed
time. The integrated identity and the energy formula hold on common path events. -/
structure Decomposition (V N : ℝ≥0 → Ω → ℝ) : Prop where
  version : ∀ r ∈ Icc s t, V r =ᵐ[P] smoothed D Y hd x r
  adapted : ∀ r ∈ Icc s t, Measurable[F r] (V r)
  paths : ∀ ω, ContinuousOn (fun r => V r ω) (Icc s t)
  square : MemLp (driftDensity D Y hd x) 2 ((clock s t).prod P)
  identity : ∀ᵐ ω ∂P, Integrable (fun q => driftDensity D Y hd x (q,ω)) (clock s t) ∧
    N s ω = 0 ∧ ∀ r ∈ Icc s t, V r ω = initial D hd x ω +
      (∫ q, driftDensity D Y hd x (q,ω) ∂clock s r) + N r ω
  mart : Martingale N F P
  continuous : ∀ ω, Continuous (fun r => N r ω)
  noise : ∀ r, N r =ᵐ[P] (integralUpTo W (kernel_pred D Y (heat D.positive hd x) ε)
    (kernel_mem D Y (heat D.positive hd x) ε) r : Ω → ℝ)
  compensated : Martingale (compensatedSquare (kernel D Y (heat D.positive hd x) ε) N) F P
  energy : ∀ᵐ ω ∂P, ∀ r ≥ s, realEnergy (kernel D Y (heat D.positive hd x) ε) r ω =
    ∫ q, ∫ y, kernel D Y (heat D.positive hd x) ε q.toNNReal ω y ^ 2 ∂volume ∂clock s r

theorem adapted_of_version [F.IsComplete P] (hy : Smooth.Solves W ε D Y)
    (hr : r ∈ Icc s t) {V : Ω → ℝ} (hv : V =ᵐ[P] smoothed D Y hd x r) :
    Measurable[F r] V := by
  have hp : AEStronglyMeasurable[F r] (Y.state r) P := by
    rcases hr.1.eq_or_lt with h|h
    · subst r; exact Y.past
    exact past_of_represents Y.pred (Y.repr r ⟨h,hr.2⟩)
  let L := heat D.positive hd x
  have hm := L.eval.continuous.comp_aestronglyMeasurable hp
  have he := ((hv.trans (smoothed_eq D Y hd x hy hr).symm).trans
    (L.eval.coeFn_compLp' (Y.state r))).trans hm.ae_eq_mk
  intro A hA
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hm.stronglyMeasurable_mk.measurable hA)
  filter_upwards [he] with ω hw
  exact show V ω ∈ A ↔ _ from by rw [hw]; rfl

theorem decompose [F.IsComplete P] (hst : s ≤ t) (hy : Smooth.Solves W ε D Y) :
    ∃ V N, Decomposition D Y W ε hd x V N := by
  classical
  let L := heat D.positive hd x
  obtain ⟨N,hm,hn,hc,hb⟩ := compensated D Y L ε W
  let good (ω : Ω) := Integrable (fun q => driftDensity D Y hd x (q,ω)) (clock s t)
  have hg : ∀ᵐ ω ∂P, good ω := ((drift_mem D Y hd x).integrable (by norm_num)).prod_left_ae
  let V (r : ℝ≥0) (ω : Ω) := if good ω then initial D hd x ω + primitive D Y hd x r ω +
    N r ω else 0
  have hv (r : ℝ≥0) (hr : r ∈ Icc s t) : V r =ᵐ[P] smoothed D Y hd x r := by
    refine EventuallyEq.trans ?_ (modification D Y hd x hy hr (hn r))
    filter_upwards [hg] with ω hw
    exact ite_eq_left hw
  refine ⟨V,N,hv,fun r hr => adapted_of_version D Y W ε hd x hy hr (hv r hr),?_,
    drift_mem D Y hd x,?_,hm,hc,hn,hb,?_⟩
  · intro ω
    by_cases hw : good ω
    · have hi : IntegrableOn (fun q => driftDensity D Y hd x (q,ω)) (Icc (s:ℝ) t) volume :=
        by rw [integrableOn_Icc_iff_integrableOn_Ioc]; exact hw
      have hp : ContinuousOn (fun r => primitive D Y hd x r ω) (Icc s t) :=
        (intervalIntegral.continuousOn_primitive hi).comp NNReal.continuous_coe.continuousOn
          (fun _ h => ⟨h.1,h.2⟩)
      simp only [V,ite_eq_left hw]
      exact (continuousOn_const.add hp).add (hc ω).continuousOn
    simp only [V,ite_eq_right hw]
    exact continuousOn_const
  · filter_upwards [hg,hv s ⟨le_rfl,hst⟩] with ω hw he
    simp [V,hw,primitive,clock,smoothed] at he
    exact ⟨hw,he,fun _ _ => ite_eq_left hw⟩
  filter_upwards [energy_paths D Y L ε] with ω hw
  exact hw.2.2

/-- Lemma 2.33 for the actual solution of (5), on the same white noise. -/
theorem solution_decomposition [F.IsComplete P] (hst : s ≤ t) :
    ∃ V N, Decomposition D (Smooth.solution W ε D) W ε hd x V N :=
  decompose D _ W ε hd x hst (Smooth.solution_solves W ε D)

end SheTheorem.Linear.Point
