module
public import SheTheorem.BackwardCutoff

@[expose] public section
open Topology Filter MeasureTheory Set Real
open scoped NNReal
noncomputable section
namespace SheTheorem.Backward
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {T : ℝ≥0} {G B u : SolutionField Ω}
  {τ : Ω → WithTop ℝ≥0} {b σ : Coefficient}

def Growth (P : Measure Ω) (G : SolutionField Ω) (T : ℝ≥0) (κ : PositiveExponent) : Prop :=
  ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ q ≤ T, ∀ x, ‖G q ω x‖ ≤ C * exp (κ.val * |x|)

omit [IsProbabilityMeasure P] in
theorem stopped_growth (hH : ConditionH b σ) (κ : PositiveExponent) {n : ℝ}
    (hloc : ∀ᵐ ω ∂P, ∀ q ≤ T, (q : WithTop ℝ≥0) ≤ τ ω →
      ∀ y, temWeight κ y * |u q ω y| ≤ n) :
    Growth P (stopField τ (driftSlice b u)) T κ ∧ Growth P (stoppedDiffusion τ σ u) T κ := by
  obtain ⟨_,_,hg⟩ := hH
  obtain ⟨C,_,_,_,_,hc⟩ := hg T
  have h : ∀ᵐ ω ∂P, ∀ q ≤ T, ∀ x, ‖stopField τ (driftSlice b u) q ω x‖ +
      ‖stoppedDiffusion τ σ u q ω x‖ ≤ (C:ℝ)*(1+|n|) * exp (κ.val*|x|) := by
    filter_upwards [hloc] with ω hw q hq x
    unfold stoppedDiffusion stopField driftSlice
    split_ifs with hs
    · have hx := hw q hq hs.2 x
      unfold temWeight at hx
      rw [neg_mul,exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)] at hx
      rw [mul_assoc,add_mul,one_mul]
      exact (hc.growth q hq x _).trans (mul_le_mul_of_nonneg_left (add_le_add
        (one_le_exp_iff.mpr (mul_nonneg κ.property.le (abs_nonneg _)))
        (hx.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le))) C.property)
    simp only [norm_zero,add_zero]; positivity
  constructor <;> refine ⟨(C:ℝ)*(1+|n|),?_⟩ <;> filter_upwards [h] with ω hw q hq x
  · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hw q hq x)
  · exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hw q hq x)

def source (φ : SmoothTest) (T : ℝ≥0) (B : SolutionField Ω) : SolutionField Ω :=
  timeWindow 0 T (fun q ω x => φ.flow (T-q) x * B q ω x)

theorem predictable (hp : PredictableField F B) (φ : SmoothTest) (T : ℝ≥0) :
    PredictableField F (source φ T B) := by
  apply PredictableField.timeWindow
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact (φ.continuous_flow.measurable.comp ((measurable_const.sub (measurable_coe_nnreal_real.comp
    ((Picard.predictable_time (F := F)).comp measurable_fst))).prodMk measurable_snd)).mul hp

theorem cut_noise (φ : SmoothTest) (B : SolutionField Ω) (T : ℝ≥0) (n : ℕ) (q : ℝ≥0)
    (ω : Ω) (x : ℝ) :
    (tests φ T n).noise B none q ω x = cut n x * source φ T B q ω x := by
  simp only [tests,MovingTest.noise,MovingTest.sample,id_eq,source,timeWindow,
    SmoothTest.backward,SmoothTest.truncated]
  split <;> simp [mul_assoc]

theorem source_memLp (φ : SmoothTest) (hp : PredictableField F B) {κ : PositiveExponent}
    (hg : Growth P B T κ) :
    MemLp (zeroExtendField (source φ T B)) 2 (volume.prod (P.prod volume)) := by
  obtain ⟨A,hA⟩ := hg
  obtain ⟨M,_,hM⟩ := φ.exponential_tail T (a := κ.val+1) (by have := κ.property; positivity)
  let L := (Ioc (0:ℝ) T).indicator (fun _ => A*M)
  have hL : Integrable (fun t => L t ^ 2) := by
    have he : (fun t => L t ^ 2) = (Ioc (0:ℝ) T).indicator (fun _ => (A*M)^2) := by
      funext t
      by_cases ht : t ∈ Ioc (0:ℝ) T <;> simp [L,ht]
    rw [he]
    exact (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  let D (p : ℝ × Ω × ℝ) := L p.1 * exp (-1*|p.2.2|)
  have hi : Integrable (fun p => D p ^ 2) (volume.prod (P.prod volume)) := by
    have h := hL.mul_prod ((integrable_const (μ := P) (1:ℝ)).mul_prod
      (integrable_exp_neg_abs (by norm_num : (0:ℝ)<2)))
    simpa only [D,mul_pow,one_mul,← Real.exp_nat_mul,Nat.cast_ofNat,
      show ∀ x : ℝ, 2 * (-1*|x|) = -2*|x| by intro x; ring] using h
  have hm := (predictable hp φ T).measurable_zeroExtend
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  apply hi.mono (hm.pow_const 2).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_fst.ae hA)] with p hw
  rw [norm_pow,norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  simp only [zeroExtendField,source,timeWindow]
  split_ifs with ht hq
  · have hq' : p.1 ∈ Ioc (0:ℝ) T :=
      ⟨Real.toNNReal_pos.mp hq.1,Real.toNNReal_le_iff_le_coe.mp hq.2⟩
    have hs : (T:ℝ) - p.1.toNNReal ∈ Icc 0 (T:ℝ) :=
      ⟨sub_nonneg.mpr hq.2,sub_le_self _ (NNReal.coe_nonneg _)⟩
    rw [mul_comm]
    unfold D L
    rw [indicator_of_mem hq']
    exact (product_decay _ (hw _ hq.2 _) (hM _ hs _)).trans (le_abs_self _)
  all_goals rw [norm_zero]; exact norm_nonneg _

/-- L² convergence of the actual cutoff integrals to the full backward
heat test. The dominating field is the uncut source itself. -/
theorem noise_limit (W : WhiteNoise P F) (hp : PredictableField F B)
    (φ : SmoothTest) (hi : MemLp (zeroExtendField (source φ T B)) 2 (volume.prod (P.prod volume)))
    (hk : ∀ n, MemLp (zeroExtendField ((tests φ T n).noise B none)) 2
      (volume.prod (P.prod volume))) :
    Tendsto (fun n => integralUpTo W ((tests φ T n).pred hp none) (hk n) T)
      atTop (𝓝 (integralUpTo W (predictable hp φ T) hi T)) := by
  apply integralUpTo_dominated W _ _ hk hi hi
  · intro n
    filter_upwards [] with p
    simp only [zeroExtendField,cut_noise]
    split
    · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (cut_norm _ _)
    exact le_rfl
  · exact Eventually.of_forall fun _ => le_rfl
  intro q _ ω x
  apply tendsto_const_nhds.congr'
  filter_upwards [cut_eventually x] with n hn
  rw [cut_noise,hn,one_mul]

end SheTheorem.Backward
