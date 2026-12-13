module
public import SheTheorem.Linear.PointEquation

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

variable (hd : 0 < δ) (x : ℝ)

theorem restrict_mem {g : ℝ × Ω → ℝ} (hg : MemLp g 2 ((clock s t).prod P)) (hr : r ≤ t) :
    MemLp g 2 ((clock s r).prod P) :=
  hg.mono_measure (Measure.prod_mono (clock_le s hr) le_rfl)

theorem pair_drift (u : Lp ℝ 2 P) (hr : r ≤ t) :
    (∫ ω, u ω * (∫ q, driftDensity D Y hd x (q,ω) ∂clock s r) ∂P) =
      (1/2:ℝ) * (∫ q, test u (second D.positive hd x) (Y.state q.toNNReal) ∂clock s r) +
      (∫ d, ∫ ω, u ω * read (heat D.positive hd x) D.forcing (d,ω) ∂P ∂clock s r) := by
  let L := second D.positive hd x
  let B := heat D.positive hd x
  have hu := (Lp.memLp u).comp_snd (clock s r)
  have hs := hu.integrable_mul (restrict_mem (trial_mem Y L) hr)
  have hf := hu.integrable_mul (restrict_mem (forcing_mem D B) hr)
  have hi := hu.integrable_mul (restrict_mem (drift_mem D Y hd x) hr)
  simp_rw [← integral_const_mul]
  have hsw : Integrable (Function.uncurry fun ω q => u ω * driftDensity D Y hd x (q,ω))
      (P.prod (clock s r)) := hi.swap
  erw [integral_integral_swap hsw,← integral_add (hs.integral_prod_left.const_mul (1/2:ℝ) |>.congr
    (g := fun q => (1/2:ℝ) * test u L (Y.state q.toNNReal)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
      have hw := clock_mem (s := s) (t := r) hq
      rw [test_repr (Y.repr _ ⟨hw.1,hw.2.trans hr⟩)]
      rfl)) hf.integral_prod_left]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hs.prod_right_ae,hf.prod_right_ae]
    with q hq h₁ h₂
  have hq' := clock_mem hq
  rw [test_repr (Y.repr _ ⟨hq'.1,hq'.2.trans hr⟩),← integral_const_mul]
  erw [← integral_add (h₁.const_mul (1/2:ℝ)) h₂]
  apply integral_congr_ae
  filter_upwards [] with ω
  simp only [Pi.mul_apply,driftDensity,read,L,B]
  ring

def primitive (r : ℝ≥0) (ω : Ω) := ∫ q, driftDensity D Y hd x (q,ω) ∂clock s r

theorem primitive_mem (hr : r ≤ t) : MemLp (primitive D Y hd x r) 2 P :=
  integral_memLp (restrict_mem (drift_mem D Y hd x) hr)

theorem state_eq (hy : Smooth.Solves W ε D Y) (hr : r ∈ Icc s t) :
    (heat D.positive hd x).eval.compLp (Y.state r) =
      (heat D.positive hd x).eval.compLp D.initial +
        (primitive_mem D Y hd x hr.2).toLp _ +
        integralUpTo W (kernel_pred D Y (heat D.positive hd x) ε)
          (kernel_mem D Y (heat D.positive hd x) ε) r := by
  apply ext_inner_left ℝ
  intro u
  rw [inner_add_right,inner_add_right,← pair_column u _ (primitive_mem D Y hd x hr.2).coeFn_toLp]
  unfold primitive
  rw [pair_drift D Y hd x u hr.2,← add_assoc]
  exact test_decomposition D Y hy hr u hd x

/-- The smoothed physical process. Its initial slice does not read the
arbitrary value of the predictable field on the left boundary. -/
def smoothed (r : ℝ≥0) (ω : Ω) :=
  if r = s then initial D hd x ω else heatAverage (Y.field r ω) δ x

theorem smoothed_eq (hy : Smooth.Solves W ε D Y) (hr : r ∈ Icc s t) :
    ((heat D.positive hd x).eval.compLp (Y.state r) : Ω → ℝ) =ᵐ[P] smoothed D Y hd x r := by
  rcases hr.1.eq_or_lt with e|h
  · subst r
    rw [(hy s hr).2,Smooth.step_start W ε D Y hr.2]
    rw [show smoothed D Y hd x s = initial D hd x from funext fun ω => ite_eq_left rfl]
    exact
      (heat D.positive hd x).eval.coeFn_compLp' D.initial
  filter_upwards [section_eq (heat D.positive hd x) (Y.repr r ⟨h,hr.2⟩)] with ω he
  rw [he,heat_eval,smoothed,ite_eq_right h.ne']

theorem modification (hy : Smooth.Solves W ε D Y) (hr : r ∈ Icc s t)
    {N : ℝ≥0 → Ω → ℝ} (hn : N r =ᵐ[P]
      (integralUpTo W (kernel_pred D Y (heat D.positive hd x) ε)
        (kernel_mem D Y (heat D.positive hd x) ε) r : Ω → ℝ)) :
    (fun ω => initial D hd x ω + primitive D Y hd x r ω + N r ω) =ᵐ[P] smoothed D Y hd x r := by
  have he := smoothed_eq D Y hd x hy hr
  rw [state_eq D Y hd x hy hr] at he
  let X := (heat D.positive hd x).eval.compLp D.initial
  let A := (primitive_mem D Y hd x hr.2).toLp _
  let M := integralUpTo W (kernel_pred D Y (heat D.positive hd x) ε)
    (kernel_mem D Y (heat D.positive hd x) ε) r
  refine EventuallyEq.trans ?_ he
  filter_upwards [Lp.coeFn_add (X+A) M,Lp.coeFn_add X A,
    (heat D.positive hd x).eval.coeFn_compLp' D.initial,
    (primitive_mem D Y hd x hr.2).coeFn_toLp,hn] with ω h₁ h₂ h₃ h₄ h₅
  change _ = (X + A + M) ω
  rw [h₁,Pi.add_apply,h₂,Pi.add_apply,h₅]
  exact congrArg (· + M ω) (congrArg₂ (· + ·) h₃.symm h₄.symm)

end SheTheorem.Linear.Point
