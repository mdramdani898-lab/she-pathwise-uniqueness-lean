module
public import SheTheorem.WeakExistence.CoupledTen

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

def testMajor (ψ : SmoothTest) (C : ℝ≥0) (β D x : ℝ) :=
  (|ψ x| * (C * (2 + major 0 β D 0 x))) ^ 2

theorem major_integrable (ψ : SmoothTest) (C : ℝ≥0) (β D : ℝ) :
    Integrable (testMajor ψ C β D) volume := by
  let g (x : ℝ) := |ψ x| * (C * (2 + major 0 β D 0 x))
  have hg : Continuous g := ψ.smooth.continuous.abs.mul (continuous_const.mul (continuous_const.add (continuous_const.div (by fun_prop) (fun _ => Real.exp_ne_zero _))))
  have hk : HasCompactSupport g := ψ.compact.abs.mul_right
  change Integrable (fun x => g x ^ 2) volume
  simp only [sq]
  exact (hg.mul hg).integrable_of_hasCompactSupport (hk.mul_left (f:=g))

theorem row_bound (hm : Measurable Y) (ht : TenBound P T 0 β D (readPath Y))
    (hs : Measurable σ) (hg : ∀ t ≤ T, ∀ x z, |σ (t,x,z)| ≤ C * (2+|z|))
    (ψ : SmoothTest) (z : Plane) (hz : z.1.toNNReal ≤ T) :
    let X := fun ω => tested σ ψ (Y ω) z ^ 2
    MemLp X 5 P ∧ lpNorm X 5 P ≤ testMajor ψ C β D z.2 := by
  let t := z.1.toNNReal
  let q : Site T := (⟨t,hz⟩,z.2)
  let R (ω : Ω) := Y ω t z.2
  have mr : Measurable R := (CTem.continuous_joint_eval.comp
    ((continuous_eval_const t).prodMk (continuous_const (y:=z.2)))).measurable.comp hm
  have hr : MemLp R 10 P := (ht q).1
  have hb : lpNorm R 10 P ≤ major 0 β D 0 z.2 := by
    have e := (le_div_iff₀' (weight_pos 0 β q)).mpr (ht q).2
    simpa [major,weight,q,R,t,readPath] using e
  let A (ω : Ω) := 2 + ‖R ω‖
  have ha : MemLp A 10 P := (memLp_const _).add hr.norm
  have he : lpNorm A 10 P ≤ 2 + lpNorm R 10 P := by
    have hh := lpNorm_add_le (g:=fun ω => ‖R ω‖) (memLp_const (μ:=P) (p:=10) (2:ℝ)) (by norm_num)
    rw [norm_probability,abs_of_pos (by norm_num : (0:ℝ)<2),← toReal_eLpNorm,
      ← toReal_eLpNorm (f:=fun ω => ‖R ω‖),eLpNorm_norm R hr.aestronglyMeasurable] at hh
    simp only [toReal_eLpNorm] at hh; exact hh
  let B (ω : Ω) := σ (t,z.2,R ω)
  have mb : Measurable B := hs.comp (measurable_const.prodMk (measurable_const.prodMk mr))
  have hab (ω) : ‖B ω‖ ≤ (C:ℝ) * A ω := by
    simp only [B,A,Real.norm_eq_abs]; exact hg t hz z.2 (R ω)
  have ht' : MemLp B 10 P := (ha.const_mul (C:ℝ)).mono' mb.aestronglyMeasurable (ae_of_all _ hab)
  have hn := lpNorm_mono_real (ha.const_mul (C:ℝ)) hab
  rw [norm_scale,abs_of_nonneg C.coe_nonneg] at hn
  have hh := square_ten (ht'.const_mul (ψ z.2))
  refine ⟨hh.1,hh.2.trans_le ?_⟩
  rw [norm_scale]
  apply pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) lpNorm_nonneg)
  exact mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul_of_nonneg_left
    (he.trans (add_le_add_right hb _)) C.coe_nonneg)) (abs_nonneg _)

def costTest (T : ℝ≥0) (ψ : SmoothTest) (C : ℝ≥0) (β D : ℝ) :=
  ∫ z : Plane, testMajor ψ C β D z.2 ∂(volume.restrict (Ioc (0:ℝ) T)).prod volume

theorem energy_five (hm : Measurable Y) (ht : TenBound P T 0 β D (readPath Y))
    (hs : Measurable σ) (hg : ∀ t ≤ T, ∀ x z, |σ (t,x,z)| ≤ C * (2+|z|))
    (hH : ConditionH b σ) (ψ : SmoothTest) :
    let X := realEnergy (testedDiffusion σ (readPath Y) ψ) T
    MemLp X 5 P ∧ lpNorm X 5 P ≤ costTest T ψ C β D := by
  let S := Ioc (0:ℝ) T
  let ν := (volume.restrict S).prod (volume : Measure ℝ)
  let G (p : Plane × Ω) := if p.1.1 ∈ S then tested σ ψ (Y p.2) p.1 ^ 2 else (0:ℝ)
  let J (z : Plane) := testMajor ψ C β D z.2
  have hJ : Integrable J ν := by
    have e := (show Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict S) from
      integrableOn_const measure_Ioc_lt_top.ne).mul_prod (major_integrable ψ C β D)
    simpa [J,ν] using e
  have mt : Measurable (fun p : Plane × Ω => p.1.1.toNNReal) :=
    measurable_real_toNNReal.comp measurable_fst.fst
  have mx : Measurable (fun p : Plane × Ω => Y p.2 p.1.1.toNNReal p.1.2) :=
    (CTem.continuous_joint_eval.comp ((continuous_eval.comp continuous_fst).prodMk continuous_snd)).measurable.comp
      (((hm.comp measurable_snd).prodMk mt).prodMk measurable_fst.snd)
  have mg : Measurable G := Measurable.ite (measurable_fst.fst measurableSet_Ioc)
    (((ψ.smooth.continuous.measurable.comp measurable_fst.snd).mul
      (hs.comp (mt.prodMk (measurable_fst.snd.prodMk mx)))).pow_const 2) measurable_const
  have hn (p) : 0 ≤ G p := by unfold G; split <;> positivity
  have hb (z : Plane) : MemLp (fun ω => G (z,ω)) 5 P ∧ lpNorm (fun ω => G (z,ω)) 5 P ≤ J z := by
    by_cases hz : z.1 ∈ S
    · simpa only [G,hz,ite_true,J] using
        row_bound hm ht hs hg ψ z (Real.toNNReal_le_iff_le_coe.mpr hz.2)
    · simp [G,hz,J,testMajor,sq_nonneg]
  have hi : Integrable G (ν.prod P) := by
    apply (integrable_prod_iff mg.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun z => (hb z).1.integrable (by norm_num),?_⟩
    apply hJ.mono' mg.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
      ← lpNorm_one_eq_integral_norm (hb z).1.aestronglyMeasurable]
    apply le_trans _ (hb z).2
    rw [← toReal_eLpNorm,← toReal_eLpNorm]
    exact ENNReal.toReal_mono (hb z).1.ne (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  obtain ⟨h₁,h₂⟩ := minkowski_five hi hn hJ hb
  have he : (fun ω => ∫ z, G (z,ω) ∂ν) =ᵐ[P] realEnergy (testedDiffusion σ (readPath Y) ψ) T := by
    filter_upwards [hi.prod_left_ae] with ω hω
    change (∫ z, G (z,ω) ∂ν) = realEnergy (testedDiffusion σ (readPath id) ψ) T (Y ω)
    rw [energy_accum hs hH,integral_prod _ hω]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
    simp only [G,S,hs',ite_true]
  exact ⟨h₁.ae_eq he,(norm_congr he).symm.le.trans h₂⟩

end SheTheorem.JointLaw
