module
public import SheTheorem.WeakExistence.EnergyVitali

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw
open Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {Y : Ω → FieldPath}

open Moments
variable {b σ : Coefficient} {φ : StateMollifier} {f : CTem} {T : ℝ≥0}
    {β D : ℝ} {C : ℝ≥0}

def probeCost (ψ : SmoothTest) (T : ℝ≥0) (M : ℝ) :=
  ∫ _s in Ioc (0:ℝ) (T:ℝ), ∫ _x in tsupport ψ.val, M^2

theorem cross_bound (h : ConditionH b σ) (hs : Measurable σ)
    (ψ : SmoothTest) (v : FieldPath) (T : ℝ≥0)
    {a : Plane → ℝ} {M : ℝ} (ha : ∀ z, ‖a z‖ ≤ M) :
    ‖cross σ ψ a v T‖ ≤ realEnergy (testedDiffusion σ (readPath id) ψ) T v + probeCost ψ T M := by
  let H := testedDiffusion σ (readPath (id : FieldPath → FieldPath)) ψ
  have hf : pathEnergy H T v ≠ ∞ :=
    (testedDiffusion_localL2 h (path_tempered sample (fun _ => v)) ψ T).exists.choose_spec
  have hm : Measurable (spatialEnergy H v) :=
    ((tested_meas hs ψ v).pow_const 2).eNorm.lintegral_prod_right'
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf
  have hk := ψ.compact.isCompact
  let K := tsupport ψ.val
  let J (x : ℝ) := K.indicator (fun _ => M^2) x
  have hj : Integrable J volume :=
    (integrableOn_const hk.measure_lt_top.ne).integrable_indicator hk.measurableSet
  have he : (∫ _x in K, M^2) = ∫ x, J x := (integral_indicator hk.measurableSet).symm
  change ‖∫ s in Ioc (0:ℝ) T, ∫ x, tested σ ψ v (s,x) * a (s,x)‖ ≤
    (∫⁻ s in Ioc (0:ℝ) T, spatialEnergy H v s).toReal + ∫ _s in Ioc (0:ℝ) T, ∫ _x in K, M^2
  have hc : IntegrableOn (fun _ => ∫ x, J x) (Ioc (0:ℝ) T) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  rw [← integral_toReal hm.aemeasurable (ae_lt_top hm hf),he,← integral_add hi hc]
  apply norm_integral_le_of_norm_le (hi.add hc)
  filter_upwards [ae_lt_top hm hf] with s hfin
  have ms : Measurable (fun x => tested σ ψ v (s,x)^2) :=
    ((tested_meas hs ψ v).comp ((measurable_const (a:=s)).prodMk measurable_id)).pow_const 2
  have hg : Integrable (fun x => tested σ ψ v (s,x)^2) volume :=
    ⟨ms.aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr hfin⟩
  have eq : (spatialEnergy H v s).toReal = ∫ x, tested σ ψ v (s,x)^2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) ms.aestronglyMeasurable]
    unfold spatialEnergy
    simp only [Real.eNorm_eq_ofReal (sq_nonneg _)]
    rfl
  rw [Pi.add_apply,eq,← integral_add hg hj]
  apply norm_integral_le_of_norm_le (hg.add hj)
  refine ae_of_all _ fun x => ?_
  rw [Pi.add_apply]
  by_cases hx : x ∈ K
  · rw [norm_mul,show J x = M^2 from indicator_of_mem hx _]
    apply (mul_le_mul_of_nonneg_left (ha _) (norm_nonneg _)).trans
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (tested σ ψ v (s,x)),sq_nonneg (|tested σ ψ v (s,x)| - M)]
  · have hz : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [tested,hz,J,hx]

theorem cross_meas (hs : Measurable σ) (ψ : SmoothTest) (T : ℝ≥0)
    {a : Plane → ℝ} (ha : Measurable a) : Measurable (fun v => cross σ ψ a v T) := by
  have mt : Measurable (fun z : (FieldPath × ℝ) × ℝ => z.1.2.toNNReal) :=
    measurable_real_toNNReal.comp measurable_fst.snd
  have mx : Measurable (fun z : (FieldPath × ℝ) × ℝ => z.1.1 z.1.2.toNNReal z.2) :=
    (CTem.continuous_joint_eval.comp ((continuous_eval.comp continuous_fst).prodMk continuous_snd)).measurable.comp
      ((measurable_fst.fst.prodMk mt).prodMk measurable_snd)
  have mh := ((ψ.smooth.continuous.measurable.comp measurable_snd).mul
    (hs.comp (mt.prodMk (measurable_snd.prodMk mx)))).mul
    (ha.comp (measurable_fst.snd.prodMk measurable_snd))
  exact (mh.stronglyMeasurable.integral_prod_right' (ν:=volume)).integral_prod_right'
    (ν:=volume.restrict (Ioc (0:ℝ) T)) |>.measurable

theorem cross_five (h : ConditionH b σ) (hs : Measurable σ)
    (ψ : SmoothTest) (T : ℝ≥0) (my : Measurable Y)
    {a : Plane → ℝ} (ha : Measurable a) {M : ℝ} (hm : ∀ z, ‖a z‖ ≤ M)
    (he : MemLp (realEnergy (testedDiffusion σ (readPath Y) ψ) T) 5 P ∧
      lpNorm (realEnergy (testedDiffusion σ (readPath Y) ψ) T) 5 P ≤ D) :
    MemLp (fun ω => cross σ ψ a (Y ω) T) 5 P ∧
      lpNorm (fun ω => cross σ ψ a (Y ω) T) 5 P ≤ D + lpNorm (fun _ => probeCost ψ T M) 5 P := by
  have hg := he.1.add (memLp_const (probeCost ψ T M))
  have hb (ω) := cross_bound h hs ψ (Y ω) T hm
  exact ⟨hg.mono' ((cross_meas hs ψ T ha).comp my).aestronglyMeasurable (ae_of_all _ hb),
    (lpNorm_mono_real hg hb).trans ((lpNorm_add_le he.1 (by norm_num)).trans
      (add_le_add_left he.2 _))⟩

theorem Coupling.cross_vitali (c : Coupling W b σ φ f) {γ : ℝ} (h : ConditionHAt b σ γ)
    (hb : Measurable b) (hs : Measurable σ) (ψ : SmoothTest) (T : ℝ≥0)
    {a : Plane → ℝ} (ha : Measurable a) {M : ℝ} (hm : ∀ z, ‖a z‖ ≤ M) :
    let X := fun n u => cross (regularizeState φ σ (c.index n)) ψ a (c.path n u) T
    let L := fun u => cross σ ψ a (c.target u) T
    UnifIntegrable X 1 sample ∧ Tendsto (fun n => eLpNorm (X n - L) 1 sample) atTop (𝓝 0) := by
  obtain ⟨D,hD,hl⟩ := c.energy_bounds h hs ψ T
  have hX (n) := cross_five (condition_regularized h hs φ (Nat.succ_pos (c.k n)))
    (measurable_regularizeState φ hs _) ψ T (c.ma n).fst ha hm (hD n)
  have hL := cross_five ⟨γ,h⟩ hs ψ T c.ml.fst ha hm hl
  have hu := ui_of_five hX
  exact ⟨hu,tendsto_Lp_finite_of_tendsto_ae le_rfl (by simp)
    (fun n => (hX n).1.aestronglyMeasurable) (hL.1.mono_exponent (by norm_num)) hu
    ((c.test_limits h hb hs).mono fun _ he => (he ψ T).2.2.2 a ha ⟨M,hm⟩)⟩

end SheTheorem.JointLaw
