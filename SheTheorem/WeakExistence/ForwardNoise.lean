module
public import SheTheorem.WeakExistence.ForwardDual

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw.Forward
open Picard WeightedConvolution HilbertIntegral
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {Y : Ω → FieldPath}
    {b σ : Coefficient} {f : CTem} {T r : ℝ≥0} {M : ℝ} {G B : SolutionField Ω}

variable (W : WhiteNoise P F) (hp : PredictableField F B) (h : SecondBound P B T M 1)

/-- Fixed-time representatives of tested stochastic convolutions. -/
def Versions (J : SmoothTest → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ ψ r (hr : r ≤ T), J ψ r =ᵐ[P]
    (predictableIntegral W (Backward.predictable hp ψ r) (source_mem hp h ψ hr) : Ω → ℝ)

variable {J : SmoothTest → ℝ≥0 → Ω → ℝ}

theorem joint_int (hj : Versions W hp h J) (ψ : SmoothTest)
    (hm : Measurable (fun p : ℝ × Ω => J ψ p.1.toNNReal p.2)) :
    Integrable (fun p : ℝ × Ω => J ψ p.1.toNNReal p.2)
      ((volume.restrict (Ioc (0:ℝ) T)).prod P) := by
  obtain ⟨K,hK⟩ := pulse_bound ψ T
  let hb := (box_mem hp h).norm.const_mul K
  let C := ‖hb.toLp _‖^2 + 1
  have aux (r : ℝ≥0) (hr : r ≤ T) :
      Integrable (J ψ r) P ∧ (∫ ω, ‖J ψ r ω‖ ∂P) ≤ C := by
    let hf := source_mem hp h ψ hr
    let X := predictableIntegral W (Backward.predictable hp ψ r) hf
    have hi := (Lp.memLp X).integrable (by norm_num)
    have hh : ‖X‖ ≤ ‖hb.toLp _‖ := by
      rw [show ‖X‖ = _ from norm_predictableIntegral W (Backward.predictable hp ψ r) hf]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hf.coeFn_toLp,hb.coeFn_toLp] with z hz he
      rw [hz,he,source_eq,norm_mul]
      apply le_trans _ (le_abs_self _)
      rw [box,norm_mul,mul_left_comm K]
      have hw : 0 ≤ weightBox T z.1 z.2.2 := by unfold weightBox; split <;> positivity
      rw [Real.norm_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (hK _ ⟨r.property,hr⟩ _ _) (norm_nonneg _)
    refine ⟨hi.congr (hj ψ r hr).symm,?_⟩
    refine (integral_congr_ae ((hj ψ r hr).fun_comp norm)).trans_le ?_
    have hk := sq_integral X
    refine (integral_mono hi.norm (hk.1.add (integrable_const (1:ℝ))) ?_).trans ?_
    · intro ω
      simp only [Pi.add_apply,Real.norm_eq_abs]
      nlinarith [sq_abs (X ω),sq_nonneg (|X ω| - 1)]
    simp only [Pi.add_apply]
    rw [integral_add hk.1 (integrable_const _),hk.2]
    simpa [C] using add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) hh 2) (1:ℝ)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    exact (aux _ (Real.toNNReal_le_iff_le_coe.mpr hq.2)).1
  have hc : IntegrableOn (fun _ : ℝ => C) (Ioc (0:ℝ) T) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  apply hc.mono' (hm.stronglyMeasurable.norm.integral_prod_right' (ν:=P)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (aux _ (Real.toNNReal_le_iff_le_coe.mpr hq.2)).2


/-- Time Fubini for the tested convolution on the original probability space.
Only separate almost-sure identities at deterministic times are needed. -/
theorem noise_formula (hj : Versions W hp h J) (ψ : SmoothTest)
    (hm : Measurable (fun p : ℝ × Ω => J ψ.dx.dx p.1.toNNReal p.2))
    (hi : PredictableField F (instant ψ B))
    (hf : MemLp (zeroExtendField (timeWindow 0 T (instant ψ B))) 2 (noiseMeasure P)) :
    ∀ᵐ ω ∂P, IntegrableOn (fun q : ℝ => J ψ.dx.dx q.toNNReal ω) (Ioc (0:ℝ) T) ∧
      J ψ T ω - (1/2:ℝ) * (∫ q in Ioc (0:ℝ) T, J ψ.dx.dx q.toNNReal ω) =
        predictableIntegral W (hi.timeWindow 0 T) hf ω := by
  have hu := joint_int W hp h hj ψ.dx.dx hm
  refine hu.prod_left_ae.and ?_
  have ht : Integrable (J ψ T) P :=
    ((Lp.memLp _).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)).congr (hj ψ T le_rfl).symm
  let V (ω : Ω) := ∫ q in Ioc (0:ℝ) T, J ψ.dx.dx q.toNNReal ω
  have hv : Integrable V P := hu.integral_prod_right
  refine (ht.sub (hv.const_mul (1/2:ℝ))).ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp _).integrable (by norm_num)) ?_
  intro A ha _
  obtain ⟨D,hd⟩ := event_dual W ha
  let H (z : Pt Ω) := D z * coeff B z
  have he (φ : SmoothTest) (r : ℝ≥0) (hr : r ≤ T) :
      (∫ ω in A, J φ r ω ∂P) =
        ∫ z, H z * pulse φ r z.1 z.2.2 ∂noiseMeasure P := by
    rw [integral_congr_ae (ae_restrict_of_ae (hj φ r hr)),hd]
    simp only [source_eq,H,mul_assoc]
  have hs := hu.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_le_self (s:=A)))
  have eq : (∫ ω in A, V ω ∂P) =
      ∫ q in Ioc (0:ℝ) T, ∫ z, H z * pulse ψ.dx.dx q z.1 z.2.2 ∂noiseMeasure P := by
    refine (integral_integral_swap hs).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    simpa only [Real.coe_toNNReal _ hq.1.le] using
      he ψ.dx.dx q.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hq.2)
  simp only [Pi.sub_apply]
  rw [integral_sub ht.integrableOn (hv.const_mul _).integrableOn,integral_const_mul,eq,
    he ψ T le_rfl,hd]
  have form := (dual_envelope hp h D).formula ψ
  rw [sub_eq_iff_eq_add,← sub_eq_iff_eq_add']
  simpa only [entry_eq,H,mul_assoc] using form

end SheTheorem.JointLaw.Forward
