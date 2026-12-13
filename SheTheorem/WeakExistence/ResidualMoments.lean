module
public import SheTheorem.WeakExistence.PairMoments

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

theorem five_value (hm : Measurable Y) (ht : TenBound P T 0 β D (readPath Y))
    {ψ : ℝ → ℝ} (hc : Continuous ψ) (hk : HasCompactSupport ψ) {t : ℝ≥0} (ht' : t ≤ T) :
    Five P (pairCost ψ 1 β D) (fun ω => spacePair (Y ω t) ψ) :=
  five_pair hm ht (σ:=fun q => q.2.2) measurable_snd.snd
    (fun _ _ _ z => by simp) hc hk ht'

def driftCost (ψ : SmoothTest) (C : ℝ≥0) (β D : ℝ) (T : ℝ≥0) :=
  ∫ _s in Ioc (0:ℝ) T, |(1/2:ℝ)| * pairCost ψ.second 1 β D + pairCost ψ.val C β D

theorem five_drift (hm : Measurable Y) (ht : TenBound P T 0 β D (readPath Y))
    (hb : Measurable b) (hg : ∀ t ≤ T, ∀ x z, |b (t,x,z)| ≤ C * (2+|z|))
    (ψ : SmoothTest) :
    Five P (driftCost ψ C β D T) (fun ω => driftIntegral b (readPath Y) ψ ω T) := by
  let t (s : ℝ) := min s.toNNReal T
  let G (q : ℝ × Ω) := (1/2:ℝ) * spacePair (Y q.2 (t q.1)) ψ.second +
    spacePair (fun x => b (t q.1,x,Y q.2 (t q.1) x)) ψ.val
  have mt : Measurable (fun z : (ℝ × Ω) × ℝ => t z.1.1) :=
    (measurable_real_toNNReal.comp measurable_fst.fst).min measurable_const
  have mx : Measurable (fun z : (ℝ × Ω) × ℝ => Y z.1.2 (t z.1.1) z.2) :=
    (CTem.continuous_joint_eval.comp ((continuous_eval.comp continuous_fst).prodMk continuous_snd)).measurable.comp
      (((hm.comp measurable_fst.snd).prodMk mt).prodMk measurable_snd)
  have mg : Measurable G :=
    (measurable_const.mul (mx.mul
      (ψ.second_continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable).add
    ((hb.comp (mt.prodMk (measurable_snd.prodMk mx))).mul
      (ψ.smooth.continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have e : (fun ω => driftIntegral b (readPath Y) ψ ω T) =
      (fun ω => ∫ s in Ioc (0:ℝ) T, G (s,ω)) := by
    funext ω
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp only [G,t,min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]
    rfl
  rw [e]
  apply five_integral mg (integrableOn_const measure_Ioc_lt_top.ne)
  intro s
  exact ((five_value hm ht ψ.second_continuous ψ.compact.deriv.deriv (min_le_right s.toNNReal T)).mul
    (1/2:ℝ)).add (five_pair hm ht hb hg ψ.smooth.continuous ψ.compact (min_le_right s.toNNReal T))

namespace Coupling
variable (c : Coupling W b σ φ f) {γ : ℝ}

theorem residual_five (h : ConditionHAt b σ γ) (hb : Measurable b) (ψ : SmoothTest) (T : ℝ≥0) :
    ∃ A B, (∀ n, Five sample A (fun u => driftIntegral b (readPath (c.path n)) ψ u T) ∧
      Five sample B (residual b f ψ T ∘ c.path n)) ∧
      Five sample A (fun u => driftIntegral b (readPath c.target) ψ u T) ∧
      Five sample B (residual b f ψ T ∘ c.target) := by
  obtain ⟨D,ha,hl⟩ := c.ten T ⟨1,zero_lt_one⟩
  obtain ⟨C,L,K,a,r,hT⟩ := h.2 T
  have hg : ∀ t ≤ T, ∀ x z, |b (t,x,z)| ≤ C * (2+|z|) :=
    fun t ht x z => (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((hT.growth _ ht x z).trans (mul_le_mul_of_nonneg_left (by linarith) C.coe_nonneg))
  let A := driftCost ψ C 1 D T
  let R := fun _ : Sample => spacePair f ψ.val
  let B := pairCost ψ.val 1 1 D + (lpNorm R 5 sample + A)
  have hR : Five sample (lpNorm R 5 sample) R := ⟨memLp_const _,le_rfl⟩
  have aux {Y : Sample → FieldPath} (my : Measurable Y) (hy : TenBound sample T 0 1 D (readPath Y)) :
      Five sample A (fun u => driftIntegral b (readPath Y) ψ u T) ∧
      Five sample B (residual b f ψ T ∘ Y) := by
    have hd := five_drift my hy hb hg ψ
    exact ⟨hd,(five_value my hy ψ.smooth.continuous ψ.compact le_rfl).sub (hR.add hd)⟩
  exact ⟨A,B,fun n => aux (c.ma n).fst (ha n),aux c.ml.fst hl⟩

theorem residual_L2 (h : ConditionHAt b σ γ) (hb : Measurable b) (hs : Measurable σ)
    (ψ : SmoothTest) (T : ℝ≥0) :
    MemLp (residual b f ψ T ∘ c.target) 2 sample ∧
    Tendsto (fun n => eLpNorm ((residual b f ψ T ∘ c.path n) -
      (residual b f ψ T ∘ c.target)) 2 sample) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fun u => driftIntegral b (readPath (c.path n)) ψ u T -
      driftIntegral b (readPath c.target) ψ u T) 2 sample) atTop (𝓝 0) := by
  obtain ⟨A,B,ha,hd,hl⟩ := c.residual_five h hb ψ T
  have aux {X : ℕ → Sample → ℝ} {L : Sample → ℝ} {d : ℝ}
      (hx : ∀ n, Five sample d (X n)) (hy : Five sample d L)
      (he : ∀ᵐ u ∂sample, Tendsto (fun n => X n u) atTop (𝓝 (L u))) :
      Tendsto (fun n => eLpNorm (X n - L) 2 sample) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num)
      (fun n => (hx n).1.aestronglyMeasurable) (hy.1.mono_exponent (by norm_num))
      (ui_below_five (by norm_num) (by norm_num) (D:=d) hx) he
  exact ⟨hl.1.mono_exponent (by norm_num),aux (fun n => (ha n).2) hl
    ((c.test_limits h hb hs).mono fun _ hu => (hu ψ T).2.1),
    aux (fun n => (ha n).1) hd ((c.test_limits h hb hs).mono fun _ hu => (hu ψ T).1)⟩

end Coupling
end SheTheorem.JointLaw
