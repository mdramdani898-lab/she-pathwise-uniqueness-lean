module
public import SheTheorem.WeakExistence.PicardSpace
public import SheTheorem.WeakExistence.CoefficientApproximation

@[expose] public section
open MeasureTheory Set
open scoped NNReal
noncomputable section
namespace SheTheorem.Picard

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {μ : ℝ}

/-- A coefficient on the chosen horizon, with a uniform state Lipschitz
bound. In the diffusion case only this latter bound depends on n. -/
structure Source (T : ℝ≥0) where
  f : Coefficient
  measurable : Measurable f
  C : ℝ≥0
  lip : ℝ
  growth : ∀ t ≤ T, ∀ x z, |f (t,x,z)| ≤ C * (2 + |z|)
  bound : ∀ t ≤ T, ∀ x z w, |f (t,x,z) - f (t,x,w)| ≤ lip * |z - w|

variable {b σ : Coefficient} {γ : ℝ} {C L K a d : ℝ≥0}

def drift (h : HorizonBounds b σ γ T C L K a d) (hb : Measurable b) : Source T :=
  ⟨b,hb,C,L,fun t ht x z =>
    ((le_add_of_nonneg_right (abs_nonneg _)).trans (h.growth t ht x z)).trans
      (mul_le_mul_of_nonneg_left (by linarith) C.property), h.drift⟩

def diffusion (h : HorizonBounds b σ γ T C L K a d) (hσ : Measurable σ)
    (φ : StateMollifier) {n : ℕ} (hn : 0 < n) : Source T :=
  ⟨regularizeState φ σ n, measurable_regularizeState φ hσ n, C,
    C * (1 + (n : ℝ)) * ∫ v, |deriv (φ.scaled n) v|,
    fun _ ht => h.regularized_growth φ hσ hn ht, fun _ ht => h.regularized_lipschitz φ hσ hn ht⟩

variable (A : Source T) (U V : space P F 2 T 0 μ)

def Source.field : SolutionField Ω := fun t ω x => A.f (t,x,rep U t ω x)

theorem Source.predictable : PredictableField F (A.field U) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : ℝ≥0 × Ω => p.1) := by
    apply measurable_of_Ioi
    intro s
    convert measurableSet_predictable_Ioi_prod (𝓕 := F) (i := s) MeasurableSet.univ using 1
    ext p
    simp
  exact A.measurable.comp ((ht.comp measurable_fst).prodMk (measurable_snd.prodMk
    (predictable_rep U)))

theorem Source.predictable_sub : PredictableField F (A.field U - A.field V) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact (A.predictable U).sub (A.predictable V)

def Envelope (P : Measure Ω) (T : ℝ≥0) (μ D : ℝ) (H : SolutionField Ω) : Prop :=
  ∀ t ≤ T, ∀ x, Integrable (fun ω => H t ω x ^ 2) P ∧
    (∫ ω, H t ω x ^ 2 ∂P) ≤ D * Real.exp (2*μ*|x|)

theorem Source.section_measurable (t : ℝ≥0) (x : ℝ) :
    Measurable (fun ω => A.field U t ω x) := by
  have hs : Measurable[F t] (fun ω => A.field U t ω x) := by
    have hm := (A.predictable U).measurable_section t
    let : MeasurableSpace Ω := F t
    exact hm.comp (measurable_id.prodMk measurable_const)
  exact hs.mono (F.le t) le_rfl

variable [IsProbabilityMeasure P]
theorem Source.envelope (hμ : 0 ≤ μ) :
    Envelope P T μ (2 * (A.C : ℝ)^2 * (4 + ‖U‖^2)) (A.field U) := by
  intro t ht x
  let q : Site T := (⟨t,ht⟩,x)
  have hi : Integrable (fun ω => rep U t ω x ^ 2) P :=
    (memLp_two_iff_integrable_sq (memLp_rep U q).aestronglyMeasurable).mp (memLp_rep U q)
  have hi' : Integrable (fun ω => 4 + rep U t ω x ^ 2) P := (integrable_const _).add hi
  have hb (ω : Ω) : A.field U t ω x ^ 2 ≤ 2 * (A.C : ℝ)^2 * (4 + rep U t ω x ^ 2) := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (A.growth t ht x _) 2).trans ?_
    rw [mul_pow, mul_comm 2, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith [sq_nonneg (2 - |rep U t ω x|), sq_abs (rep U t ω x)]
  have hi'' := hi'.const_mul (2 * (A.C : ℝ)^2)
  have hI : Integrable (fun ω => A.field U t ω x ^ 2) P :=
    hi''.mono' ((A.section_measurable U t x).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hb ω)
  refine ⟨hI, (integral_mono hI hi'' hb).trans ?_⟩
  rw [integral_const_mul, integral_add (integrable_const _) hi, integral_const, probReal_univ,
    one_smul, mul_assoc (2 * _ ^ 2), add_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (le_mul_of_one_le_right (by norm_num)
    (Real.one_le_exp_iff.mpr (by positivity))) (pointwise_le U q)

omit [IsProbabilityMeasure P] in
theorem Source.difference_envelope :
    Envelope P T μ (A.lip ^ 2 * ‖U - V‖ ^ 2) (A.field U - A.field V) := by
  intro t ht x
  let q : Site T := (⟨t,ht⟩,x)
  have hm := (memLp_rep U q).sub (memLp_rep V q)
  have hi : Integrable (fun ω => (rep U t ω x - rep V t ω x)^2) P :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  have hb (ω : Ω) : (A.field U t ω x - A.field V t ω x)^2 ≤
      A.lip^2 * (rep U t ω x - rep V t ω x)^2 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (A.bound t ht x _ _) 2).trans_eq
      (by rw [mul_pow, sq_abs])
  have hi' := hi.const_mul (A.lip^2)
  have hI : Integrable (fun ω => (A.field U t ω x - A.field V t ω x)^2) P :=
    hi'.mono' (((A.section_measurable U t x).sub (A.section_measurable V t x)).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hb ω)
  refine ⟨hI, (integral_mono hI hi' hb).trans ?_⟩
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (pointwise_difference_le U V q) (sq_nonneg _)

variable {r : ℝ≥0} {x : ℝ}

theorem Source.domain (hμ : 0 ≤ μ) (hr : r ≤ T) (x : ℝ) :
    HeatDomain P (A.field U) 0 r x :=
  (heatDomain_of_exponential_secondMoment (A.predictable U) bot_le x
    (M := 2 * (A.C : ℝ)^2 * (4 + ‖U‖^2)) (a := 2*μ) (by positivity)
    (fun t ht => A.envelope U hμ t (ht.2.le.trans hr))).1

def Source.noise (W : WhiteNoise P F) (hμ : 0 ≤ μ) (hr : r ≤ T) (x : ℝ) : Lp ℝ 2 P :=
  stochasticConvolution W (A.predictable U) (A.domain U hμ hr x)

theorem Source.noise_sub (W : WhiteNoise P F) (hμ : 0 ≤ μ) (hr : r ≤ T)
    (hd : HeatDomain P (A.field U - A.field V) 0 r x) :
    A.noise U W hμ hr x - A.noise V W hμ hr x =
      stochasticConvolution W (A.predictable_sub U V) hd := by
  unfold noise stochasticConvolution predictableIntegral
  rw [← map_sub]
  apply congrArg (closureIntegral W)
  apply Subtype.ext
  let hf := (heatDomain_iff_memLp (A.predictable U)).mp (A.domain U hμ hr x)
  let hg := (heatDomain_iff_memLp (A.predictable V)).mp (A.domain V hμ hr x)
  let hk := (heatDomain_iff_memLp (A.predictable_sub U V)).mp hd
  change hf.toLp _ - hg.toLp _ = hk.toLp _
  rw [← MemLp.toLp_sub]
  apply MemLp.toLp_congr _ hk
  filter_upwards [] with z
  simp only [Pi.sub_apply, zeroExtendField, heatIntegrand]
  split <;> simp [mul_sub]

theorem weight_cancel_exp (μ x : ℝ) (r : ℝ≥0) :
    weight 0 μ (T := r) (⟨r,le_rfl⟩,x) ^ 2 * Real.exp (2*μ*|x|) = 1 := by
  unfold weight
  simp only [neg_zero, zero_mul, zero_div, zero_sub, sq, ← Real.exp_add]
  ring_nf
  exact Real.exp_zero

/-- Spatially weighted second moment of the actual difference of two scalar
stochastic integrals. The small factor is of order √r, not just a coefficient bound. -/
theorem Source.noise_sq_le (W : WhiteNoise P F) (hμ : 0 ≤ μ) (hr : r ≤ T) (x : ℝ) :
    Real.exp (-μ*|x|)^2 * ‖A.noise U W hμ hr x - A.noise V W hμ hr x‖^2 ≤
      2 * Real.exp (μ^2 * r) * (Real.sqrt r / Real.sqrt Real.pi) *
        A.lip^2 * ‖U - V‖^2 := by
  obtain ⟨hd,he⟩ := heatDomain_of_exponential_secondMoment
    (A.predictable_sub U V) (s := 0) (r := r) (P := P) bot_le x
    (M := A.lip^2 * ‖U - V‖^2) (a := 2*μ) (by positivity)
    (fun t ht => A.difference_envelope U V t (ht.2.le.trans hr))
  rw [A.noise_sub U V W hμ hr hd, norm_sq_stochasticConvolution]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  rw [NNReal.coe_zero, sub_zero]
  have h1 : Real.exp (-μ*|x|)^2 * Real.exp (2*μ*x + (2*μ)^2*r/4) ≤ Real.exp (μ^2*r) := by
    rw [sq (Real.exp _), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self x) hμ]
  have h2 : Real.exp (-μ*|x|)^2 * Real.exp (-(2*μ)*x + (2*μ)^2*r/4) ≤ Real.exp (μ^2*r) := by
    rw [sq (Real.exp _), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs x) hμ]
  have h := mul_le_mul_of_nonneg_right (add_le_add h1 h2)
    (show 0 ≤ Real.sqrt r / Real.sqrt Real.pi * A.lip^2 * ‖U - V‖^2 by positivity)
  convert h using 1 <;> ring

end SheTheorem.Picard
