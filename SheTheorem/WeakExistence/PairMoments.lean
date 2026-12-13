module
public import SheTheorem.WeakExistence.PastTests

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

def Five (P : Measure Ω) (D : ℝ) (X : Ω → ℝ) := MemLp X 5 P ∧ lpNorm X 5 P ≤ D

variable {X Z : Ω → ℝ} {A : ℝ}
omit [IsProbabilityMeasure P] in
theorem Five.add (h : Five P D X) (k : Five P A Z) : Five P (D+A) (fun u => X u + Z u) :=
  ⟨h.1.add k.1,(lpNorm_add_le h.1 (by norm_num)).trans (add_le_add h.2 k.2)⟩
omit [IsProbabilityMeasure P] in
theorem Five.sub (h : Five P D X) (k : Five P A Z) : Five P (D+A) (fun u => X u - Z u) :=
  ⟨h.1.sub k.1,(lpNorm_sub_le h.1 (by norm_num)).trans (add_le_add h.2 k.2)⟩
omit [IsProbabilityMeasure P] in
theorem Five.mul (h : Five P D X) (r : ℝ) : Five P (|r| * D) (fun u => r * X u) :=
  ⟨h.1.const_mul _, (norm_scale _ _).trans_le (mul_le_mul_of_nonneg_left h.2 (abs_nonneg _))⟩

theorem five_integral {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν]
    {G : α × Ω → ℝ} {J : α → ℝ} (mg : Measurable G) (hj : Integrable J ν)
    (hh : ∀ z, Five P (J z) (fun ω => G (z,ω))) :
    Five P (∫ z, J z ∂ν) (fun ω => ∫ z, G (z,ω) ∂ν) := by
  have hi : Integrable G (ν.prod P) := by
    apply (integrable_prod_iff mg.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun z => (hh z).1.integrable (by norm_num),?_⟩
    apply hj.mono' mg.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
      ← lpNorm_one_eq_integral_norm (hh z).1.aestronglyMeasurable]
    apply le_trans _ (hh z).2
    rw [← toReal_eLpNorm,← toReal_eLpNorm]
    exact ENNReal.toReal_mono (hh z).1.ne (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  have hm := minkowski_five hi.norm (fun _ => norm_nonneg _) hj (fun z =>
    ⟨(hh z).1.norm,(lpNorm_norm (hh z).1.aestronglyMeasurable _).trans_le (hh z).2⟩)
  have hb (ω) := norm_integral_le_integral_norm (fun z => G (z,ω)) (μ:=ν)
  exact ⟨hm.1.mono' mg.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable (ae_of_all _ hb),
    (lpNorm_mono_real hm.1 hb).trans hm.2⟩

def pairCost (ψ : ℝ → ℝ) (C : ℝ≥0) (β D : ℝ) :=
  ∫ x, |ψ x| * (C * (2 + major 0 β D 0 x))

theorem five_pair (hm : Measurable Y) (ht : TenBound P T 0 β D (readPath Y))
    (hs : Measurable σ) (hg : ∀ t ≤ T, ∀ x z, |σ (t,x,z)| ≤ C * (2+|z|))
    {ψ : ℝ → ℝ} (hc : Continuous ψ) (hk : HasCompactSupport ψ) {t : ℝ≥0} (ht' : t ≤ T) :
    Five P (pairCost ψ C β D) (fun ω => spacePair (fun x => σ (t,x,Y ω t x)) ψ) := by
  let G (p : ℝ × Ω) := σ (t,p.1,Y p.2 t p.1) * ψ p.1
  let J (x : ℝ) := |ψ x| * (C * (2 + major 0 β D 0 x))
  have mv : Measurable (fun p : ℝ × Ω => Y p.2 t p.1) :=
    (CTem.continuous_joint_eval.comp (((continuous_eval_const t).comp continuous_snd).prodMk
      continuous_fst)).measurable.comp (measurable_fst.prodMk (hm.comp measurable_snd))
  have mg : Measurable G := (hs.comp (measurable_const.prodMk (measurable_fst.prodMk mv))).mul
    (hc.measurable.comp measurable_fst)
  have mj : Continuous J := hc.abs.mul (continuous_const.mul
    (continuous_const.add (continuous_const.div (by fun_prop) (fun _ => Real.exp_ne_zero _))))
  apply five_integral mg (mj.integrable_of_hasCompactSupport hk.abs.mul_right)
  intro x
  let q : Site T := (⟨t,ht'⟩,x)
  let R (ω : Ω) := Y ω t x
  have hr : MemLp R 10 P := (ht q).1
  have hb : lpNorm R 10 P ≤ major 0 β D 0 x := by
    have e := (le_div_iff₀' (weight_pos 0 β q)).mpr (ht q).2
    simpa [major,weight,q,R,readPath] using e
  let B (ω : Ω) := 2 + ‖R ω‖
  have ha : MemLp B 10 P := (memLp_const _).add hr.norm
  have he : lpNorm B 10 P ≤ 2 + lpNorm R 10 P := by
    have hh := lpNorm_add_le (g:=fun ω => ‖R ω‖) (memLp_const (μ:=P) (p:=10) (2:ℝ)) (by norm_num)
    rw [norm_probability,abs_of_pos (by norm_num : (0:ℝ)<2),lpNorm_norm hr.aestronglyMeasurable] at hh
    exact hh
  have hab (ω) : ‖G (x,ω)‖ ≤ |ψ x| * ((C:ℝ) * B ω) := by
    simp only [G,B,R,norm_mul,Real.norm_eq_abs]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hg t ht' x _) (abs_nonneg _)
  have hu := (ha.const_mul (C:ℝ)).const_mul |ψ x|
  have hv : MemLp (fun ω => G (x,ω)) 10 P := hu.mono'
    (mg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ hab)
  refine ⟨hv.mono_exponent (by norm_num),?_⟩
  have hn := lpNorm_mono_real hu hab
  rw [norm_scale,norm_scale,abs_abs,abs_of_nonneg C.coe_nonneg] at hn
  apply le_trans _ (hn.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (he.trans (add_le_add_right hb _)) C.coe_nonneg) (abs_nonneg _)))
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  exact ENNReal.toReal_mono hv.ne (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

end SheTheorem.JointLaw
