module
public import SheTheorem.Moments.WindowTen

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Moments

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {ν : Measure α} {X Y : Ω → ℝ} {p : ℝ≥0∞}

theorem norm_congr (h : X =ᵐ[P] Y) : lpNorm X p P = lpNorm Y p P := by
  rw [← toReal_eLpNorm,← toReal_eLpNorm,eLpNorm_congr_ae h]

theorem norm_scale (c : ℝ) (X : Ω → ℝ) :
    lpNorm (fun ω => c * X ω) p P = |c| * lpNorm X p P := by
  simpa only [Pi.smul_def, smul_eq_mul, coe_nnNorm,Real.norm_eq_abs] using
    lpNorm_const_smul (p := p) c X P

theorem closed_bound {f : ℕ → Ω → ℝ} {M : ℝ}
    (ht : TendstoInMeasure P f atTop X)
    (hf : ∀ n, MemLp (f n) p P ∧ lpNorm (f n) p P ≤ M) :
    MemLp X p P ∧ lpNorm X p P ≤ M := by
  have hn := lpNorm_nonneg.trans (hf 0).2
  have hh : eLpNorm X p P ≤ ENNReal.ofReal M := by
    apply eLpNorm_le_of_tendstoInMeasure _ ht (fun n => (hf n).1.aestronglyMeasurable)
    filter_upwards with n
    rw [ENNReal.le_ofReal_iff_toReal_le (hf n).1.ne hn,toReal_eLpNorm]
    exact (hf n).2
  have hi := hh.trans_lt ENNReal.ofReal_lt_top
  rw [ENNReal.le_ofReal_iff_toReal_le hi.ne hn,toReal_eLpNorm] at hh
  exact ⟨hi,hh⟩

theorem square_ten (hx : MemLp X 10 P) :
    MemLp (fun ω => X ω ^ 2) 5 P ∧
    lpNorm (fun ω => X ω ^ 2) 5 P = lpNorm X 10 P ^ 2 := by
  constructor
  · apply (integrable_norm_rpow_iff (hx.aestronglyMeasurable.pow 2) (by norm_num : (5:ℝ≥0∞) ≠ 0) (by simp)).mp
    have hh := hx.integrable_norm_rpow (by norm_num) (by simp)
    simp only [ENNReal.toReal_ofNat,Pi.pow_apply,norm_pow] at hh ⊢
    simpa only [← Real.rpow_natCast_mul (norm_nonneg _),Nat.cast_ofNat,
      show (2:ℝ)*5 = 10 by norm_num] using hh
  apply (pow_left_inj₀ lpNorm_nonneg (sq_nonneg _) (by decide : 5 ≠ (0:ℕ))).mp
  rw [← pow_mul]
  have ha := norm_moment (n := 5) (by decide) (hx.aestronglyMeasurable.pow 2)
  have hb := norm_moment (n := 10) (by decide) hx.aestronglyMeasurable
  simp only [Nat.cast_ofNat, Pi.pow_apply,norm_pow,← pow_mul] at ha hb
  exact ha.trans hb.symm

theorem of_square_five (hx : AEStronglyMeasurable X P)
    (hy : MemLp (fun ω => X ω ^ 2) 5 P) : MemLp X 10 P := by
  apply (integrable_norm_rpow_iff hx (by norm_num : (10:ℝ≥0∞) ≠ 0) (by simp)).mp
  have hh := hy.integrable_norm_rpow (by norm_num) (by simp)
  simp only [ENNReal.toReal_ofNat,norm_pow] at hh ⊢
  simpa only [← Real.rpow_natCast_mul (norm_nonneg _),Nat.cast_ofNat,
    show (2:ℝ)*5 = 10 by norm_num] using hh

variable [IsProbabilityMeasure P]

theorem dual_five (hx : MemLp X 5 P) (hn : ∀ ω, 0 ≤ X ω)
    (hy : B P Y) (hp : ∀ ω, 0 ≤ Y ω) :
    (∫ ω, X ω * Y ω ^ 4 ∂P) ≤ lpNorm X 5 P * lpNorm Y 5 P ^ 4 := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg
    (p := 5) (q := 5/4) (by rw [Real.holderConjugate_iff]; norm_num)
    (Eventually.of_forall hn) (Eventually.of_forall fun ω => pow_nonneg (hp ω) 4)
    (show MemLp X (ENNReal.ofReal 5) P by simpa)
    (MemLp.mono_exponent (hy.pow 4) le_top)
  have e (ω) : (Y ω ^ 4) ^ (5/4:ℝ) = Y ω ^ (5:ℝ) := by
    rw [← Real.rpow_natCast_mul (hp _)]
    norm_num
  have hv : MemLp Y 5 P := MemLp.mono_exponent hy le_top
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hx.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hv.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,Real.norm_of_nonneg (hn _),Real.norm_of_nonneg (hp _)]
  have h0 : 0 ≤ ∫ ω, Y ω ^ (5:ℝ) ∂P := integral_nonneg fun _ => Real.rpow_nonneg (hp _) _
  rw [← Real.rpow_mul_natCast h0,show (5:ℝ)⁻¹ * ↑(4:ℕ) = 1/(5/4:ℝ) by norm_num,← one_div (5:ℝ)]
  simpa only [e] using h

variable [SFinite ν]

/-- Scalar Minkowski at exponent five. No separability of the sample space
is needed. Test with the fourth power of a bounded truncation. -/
theorem minkowski_five {G : α × Ω → ℝ} {J : α → ℝ}
    (hi : Integrable G (ν.prod P)) (hn : ∀ z, 0 ≤ G z) (hj : Integrable J ν)
    (hb : ∀ z, MemLp (fun ω => G (z,ω)) 5 P ∧ lpNorm (fun ω => G (z,ω)) 5 P ≤ J z) :
    let A ω := ∫ z, G (z,ω) ∂ν
    MemLp A 5 P ∧ lpNorm A 5 P ≤ ∫ z, J z ∂ν := by
  let A ω := ∫ z, G (z,ω) ∂ν
  let Y (n : ℕ) (ω : Ω) := min (A ω) (n:ℝ)
  have ha : Integrable A P := hi.integral_prod_right
  have hy (n ω) : 0 ≤ Y n ω := le_min (integral_nonneg fun _ => hn _) (by positivity)
  have hm (n) : AEStronglyMeasurable (Y n) P := (ha.aemeasurable.min aemeasurable_const).aestronglyMeasurable
  have ht : TendstoInMeasure P Y atTop A := by
    apply tendstoInMeasure_of_tendsto_ae hm
    filter_upwards with ω
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (A ω))] with n he
    exact (min_eq_left he).symm
  apply closed_bound ht
  intro n
  have byn : B P (Y n) := MemLp.of_bound (hm n) n (Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (hy ..)]; exact min_le_right ..)
  refine ⟨MemLp.mono_exponent byn le_top,?_⟩
  have hjn : 0 ≤ ∫ z, J z ∂ν := integral_nonneg (fun z => lpNorm_nonneg.trans (hb z).2)
  rcases (lpNorm_nonneg (f := Y n) (p := 5) (μ := P)).eq_or_lt with e|e
  · exact e.symm.le.trans hjn
  have hm' : AEStronglyMeasurable (fun p : α × Ω => Y n p.2 ^ 4) (ν.prod P) :=
    ((hm n).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).pow 4
  have hv := hi.mul_bdd hm' (c := (n:ℝ)^4) (Eventually.of_forall fun z => by
    rw [norm_pow,Real.norm_of_nonneg (hy ..)]
    exact pow_le_pow_left₀ (hy ..) (min_le_right ..) _)
  apply (mul_le_mul_iff_left₀ (pow_pos e 4)).mp
  calc
    _ = ∫ ω, Y n ω ^ 5 ∂P := by
      have he := norm_moment (n := 5) (by decide) (hm n)
      simp only [Real.norm_of_nonneg (hy n _),Nat.cast_ofNat] at he
      rw [← he]; ring
    _ ≤ ∫ ω, ∫ z, G (z,ω) * Y n ω ^ 4 ∂ν ∂P := by
      apply integral_mono ((byn.pow 5).int) hv.integral_prod_right
      intro ω
      simp only [integral_mul_const,pow_succ (Y n ω) 4]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)
    _ = ∫ z, ∫ ω, G (z,ω) * Y n ω ^ 4 ∂P ∂ν :=
      (integral_prod_symm _ hv).symm.trans (integral_prod _ hv)
    _ ≤ _ := by
      rw [← integral_mul_const]
      apply integral_mono hv.integral_prod_left (hj.mul_const _)
      intro z
      exact (dual_five (hb z).1 (fun _ => hn _) byn (hy n)).trans
        (mul_le_mul_of_nonneg_right (hb z).2 (by positivity))

end SheTheorem.Moments
