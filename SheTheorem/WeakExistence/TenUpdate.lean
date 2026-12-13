module
public import SheTheorem.WeakExistence.TenMajorant

@[expose] public section
open MeasureTheory Set Filter Topology SheTheorem.Moments
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {θ μ ρ D : ℝ}

theorem norm_probability (P : Measure Ω) [IsProbabilityMeasure P] (c : ℝ) :
    lpNorm (fun _ => c) 10 P = |c| := by
  rw [lpNorm_const (by norm_num) (NeZero.ne P),probReal_univ,Real.one_rpow,mul_one,
    Real.norm_eq_abs]

theorem TenBound.growth {U : space P F 2 T 0 ρ} (hu : TenBound P T θ μ D (rep U))
    (hθ : 0 ≤ θ) (hμ : 0 ≤ μ) (A : Source T) :
    TenBound P T θ μ (A.C * (2+D)) (A.field U) := by
  intro q
  let X ω := rep U q.1.val ω q.2
  let Y ω := A.field U q.1.val ω q.2
  let Z ω := (2:ℝ) + ‖X ω‖
  obtain ⟨hx,hb⟩ := hu q
  have hz : MemLp Z 10 P := (memLp_const _).add hx.norm
  have hZ : lpNorm Z 10 P ≤ 2 + lpNorm X 10 P := by
    have hh := lpNorm_add_le (g := fun ω => ‖X ω‖)
      (memLp_const (μ := P) (p := 10) (2:ℝ)) (by norm_num)
    rw [norm_probability,abs_of_pos (by norm_num : (0:ℝ)<2),← toReal_eLpNorm,
      ← toReal_eLpNorm (f := fun ω => ‖X ω‖),eLpNorm_norm X (show AEStronglyMeasurable X P from hx.aestronglyMeasurable)] at hh
    simp only [toReal_eLpNorm] at hh; exact hh
  have hg (ω) : ‖Y ω‖ ≤ (A.C:ℝ) * Z ω := by
    simp only [Y,Z,X,Real.norm_eq_abs]
    exact A.growth _ q.1.property _ _
  have ha := hz.const_mul (A.C:ℝ)
  have hy : MemLp Y 10 P := ha.mono' (A.section_measurable U _ _).aestronglyMeasurable
    (Eventually.of_forall hg)
  have hh := lpNorm_mono_real ha hg
  rw [norm_scale,abs_of_nonneg (NNReal.coe_nonneg _)] at hh
  have hw : weight θ μ q ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    rw [neg_mul,neg_div]
    exact sub_nonpos.mpr (le_trans (neg_nonpos.mpr (by positivity)) (by positivity))
  refine ⟨hy,(mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_left hZ A.C.property)) (weight_pos θ μ q).le).trans ?_⟩
  rw [mul_left_comm,mul_add (weight θ μ q)]
  apply mul_le_mul_of_nonneg_left _ A.C.property
  exact add_le_add (by linarith) hb


variable (I U : space P F 2 T 0 ρ) (B S : Source T) (W : WhiteNoise P F)

theorem update_rep (hμ : 0 ≤ ρ) (q : Site T) :
    (fun ω => rep (update U W hμ B S I) q.1 ω q.2) =ᵐ[P] fun ω =>
      rep I q.1 ω q.2 + (driftValue q.1 q.2 (B.field U) ω + S.Y U W hμ q ω) := by
  have hv := rep_ae (update U W hμ B S I) q
  rw [update_apply] at hv
  let D := B.deterministic U hμ q.1.property q.2
  let N := S.Y U W hμ q
  let w := weight 0 ρ q
  change (⇑(I.val q + w • (D + N))) =ᵐ[P] _ at hv
  have hd : (D : Ω → ℝ) =ᵐ[P] driftValue q.1 q.2 (B.field U) :=
    (B.deterministic_domain U hμ q.1.property q.2).2.coeFn_toLp
  filter_upwards [hv,Lp.coeFn_add (I.val q) (w • (D + N)), Lp.coeFn_smul w (D + N),
    Lp.coeFn_add D N,hd,rep_ae I q] with ω ha hb hc he hf hg
  apply mul_left_cancel₀ (weight_pos 0 ρ q).ne'
  rw [← ha,hb,Pi.add_apply,hc,Pi.smul_apply,smul_eq_mul,he,Pi.add_apply,hf,hg]
  exact (mul_add _ _ _).symm

variable [F.IsRightContinuous] [F.IsComplete P]

theorem update_ten (hρ : 0 ≤ ρ) (hθ : 0 < θ) (hμ : 0 ≤ μ) (hc : S.C = B.C)
    (hi : TenBound P T θ μ D (rep I)) (hu : TenBound P T θ μ (D+2) (rep U))
    (hd : T * (cost μ T * ((B.C:ℝ)*(2+(D+2)))^2 * k θ) ≤ 1)
    (hn : walshCost * (cost μ T * ((B.C:ℝ)*(2+(D+2)))^2 * k θ) ≤ 1) :
    TenBound P T θ μ (D+2) (rep (update U W hρ B S I)) := by
  let A : SolutionField Ω := fun t ω x => driftValue t x (B.field U) ω
  have ha : TenBound P T θ μ 1 A := by
    intro q
    have hh := (hu.growth hθ.le hμ B).drift hθ hμ q (B.predictable U)
      (density_estimate (B.predictable U) (B.envelope U hρ) (by positivity) q.1.property q.2).1
    exact ⟨hh.1,le_of_sq_le_sq (by rw [one_pow]; exact hh.2.trans hd) zero_le_one⟩
  have hs := hu.growth hθ.le hμ S
  rw [hc] at hs
  intro q
  have hh := hs.noise hθ hμ q W (S.predictable U) (S.domain U hρ q.1.property q.2)
  have hl : weight θ μ q * lpNorm (S.Y U W hρ q : Ω → ℝ) 10 P ≤ 1 :=
    le_of_sq_le_sq (by rw [one_pow]; exact hh.2.trans hn) zero_le_one
  have eq := update_rep I U B S W hρ q
  rw [norm_congr eq]
  obtain ⟨hi1,hi2⟩ := hi q
  obtain ⟨ha1,ha2⟩ := ha q
  refine ⟨(hi1.add (ha1.add hh.1)).ae_eq eq.symm,?_⟩
  refine (mul_le_mul_of_nonneg_left ((lpNorm_add_le
    (g := (fun ω => A q.1 ω q.2) + (S.Y U W hρ q : Ω → ℝ)) hi1 (by norm_num)).trans
    (add_le_add le_rfl (lpNorm_add_le ha1 (by norm_num)))) (weight_pos θ μ q).le).trans ?_
  rw [mul_add,mul_add]
  exact add_le_add hi2 ((add_le_add ha2 hl).trans (by norm_num))

end SheTheorem.Picard
