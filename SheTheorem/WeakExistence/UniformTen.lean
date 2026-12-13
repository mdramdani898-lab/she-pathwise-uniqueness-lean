module
public import SheTheorem.WeakExistence.TenUpdate

@[expose] public section
open MeasureTheory Set Filter Topology SheTheorem.Moments Function
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {θ ψ μ ρ D : ℝ}

omit [IsProbabilityMeasure P] in
theorem ten_closed {V : ℕ → space P F 2 T ψ ρ} {U : space P F 2 T ψ ρ}
    (ht : Tendsto V atTop (𝓝 U)) (hb : ∀ n, TenBound P T θ μ D (rep (reweight 0 (V n)))) :
    TenBound P T θ μ D (rep (reweight 0 U)) := by
  intro q
  let L (A : space P F 2 T ψ ρ) : Lp ℝ 2 P :=
    (weight 0 ρ q)⁻¹ • (reweight 0 A).val q
  have hv (A : space P F 2 T ψ ρ) :
      (L A : Ω → ℝ) =ᵐ[P] fun ω => rep (reweight 0 A) q.1 ω q.2 := by
    filter_upwards [Lp.coeFn_smul (weight 0 ρ q)⁻¹ ((reweight 0 A).val q),
      rep_ae (reweight 0 A) q] with ω e he
    simp only [L,e,Pi.smul_apply,smul_eq_mul,he,inv_mul_cancel_left₀ (weight_pos _ _ _).ne']
  have he : Tendsto (fun n => (V n).val q) atTop (𝓝 (U.val q)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (tendsto_iff_dist_tendsto_zero.mp ht)
    rw [dist_eq_norm,dist_eq_norm]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero ((V n).val - U.val) q
  have hl : Tendsto (fun n => L (V n)) atTop (𝓝 (L U)) := by
    simp only [L,reweight_apply]
    exact (he.const_smul _).const_smul _
  have hm := (tendstoInMeasure_of_tendsto_Lp hl).congr (fun n => hv (V n)) (hv U)
  have hh := closed_bound (p := 10) (M := D / weight θ μ q) hm
    (fun n => ⟨(hb n q).1,(le_div_iff₀' (weight_pos θ μ q)).mpr (hb n q).2⟩)
  exact ⟨hh.1,(le_div_iff₀' (weight_pos θ μ q)).mp hh.2⟩

variable [F.IsRightContinuous] [F.IsComplete P]
    (B S : Source T) (W : WhiteNoise P F) (α : PositiveExponent)

/-- Iterate in the existing L² space with its possibly approximation-dependent
discount ψ. The tenth-moment invariant uses a separate discount θ. -/
theorem fixed_ten (β : PositiveExponent) (I U : space P F 2 T 0 α.val) (hθ : 0 < θ) (hc : S.C = B.C)
    (hi : TenBound P T θ β.val D (rep I))
    (hd : T * (cost β.val T * ((B.C:ℝ)*(2+(D+2)))^2 * k θ) ≤ 1)
    (hn : walshCost * (cost β.val T * ((B.C:ℝ)*(2+(D+2)))^2 * k θ) ≤ 1)
    (hu : update U W α.property.le B S I = U) :
    TenBound P T θ β.val (D+2) (rep U) := by
  obtain ⟨ψ,hψ,hs⟩ := exists_discount B S α.val
  have hh := contracting_discount B S W α I hψ hs
  let J := discountedUpdate B S W α I ψ
  let V (n : ℕ) := J^[n] (reweight ψ I)
  have he : J (reweight ψ U) = reweight ψ U := by
    simp only [J,discountedUpdate,reweight_roundtrip,hu]
  have ht : Tendsto V atTop (𝓝 (reweight ψ U)) := by
    have h := hh.tendsto_iterate_fixedPoint (reweight ψ I)
    rw [← hh.fixedPoint_unique he] at h
    exact h
  have hv (n : ℕ) : TenBound P T θ β.val (D+2) (rep (reweight 0 (V n))) := by
    induction n with
    | zero =>
      simp only [V,iterate_zero_apply,reweight_roundtrip]
      exact fun q => ⟨(hi q).1,(hi q).2.trans (le_add_of_nonneg_right (by norm_num))⟩
    | succ n ih =>
      rw [show V (n+1) = J (V n) from iterate_succ_apply' ..]
      simp only [J,discountedUpdate,reweight_roundtrip]
      exact update_ten I _ B S W α.property.le hθ β.property.le hc hi ih hd hn
  simpa only [reweight_roundtrip] using ten_closed ht hv

/-- Uniform at every deterministic point for *any* of the previously
constructed mild solutions. The bound does not involve the Lipschitz constants. -/
theorem uniform_ten (β : PositiveExponent) (f : CTem) (T : ℝ≥0) (C : ℝ≥0) :
    ∃ M : ℝ, ∀ B S : Source T, B.C = C → S.C = C →
      ∀ U : space P F 2 T 0 α.val, Mild B S W α f U →
      TenBound P T 0 β.val M (rep U) := by
  obtain ⟨D,hD⟩ := initial_bound f T β
  let A := cost β.val T * ((C:ℝ)*(2+(D+2)))^2
  have hh : Tendsto (fun θ => A * k θ) atTop (𝓝 0) := by
    simpa using k_tendsto.const_mul A
  have hdt : Tendsto (fun θ => (T:ℝ) * (A * k θ)) atTop (𝓝 0) := by
    simpa using hh.const_mul (T:ℝ)
  have hnt : Tendsto (fun θ => walshCost * (A * k θ)) atTop (𝓝 0) := by
    simpa using hh.const_mul walshCost
  obtain ⟨θ,hθ,hd,hn⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((hdt.eventually (ge_mem_nhds zero_lt_one)).and
      (hnt.eventually (ge_mem_nhds zero_lt_one)))).exists
  obtain ⟨I,hi⟩ := initial_class P F f T α 2
  have hj : TenBound P T θ β.val D (rep I) := by
    intro q
    refine ⟨(memLp_const _).ae_eq (hi q).symm,?_⟩
    rw [norm_congr (hi q),norm_probability]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (hD q)
    apply Real.exp_le_exp.mpr
    gcongr
  refine ⟨Real.exp (θ*T/2) * (D+2),?_⟩
  intro B S hb hs U hu q
  have hu' := (mild_iff_fixed B S W α f I U hi).mp hu
  have hv := fixed_ten B S W α β I U hθ (hs.trans hb.symm) hj (by rw [hb]; exact hd)
    (by rw [hb]; exact hn) hu' q
  refine ⟨hv.1,?_⟩
  rw [weight_ratio θ 0,sub_zero,mul_assoc]
  exact mul_le_mul (Real.exp_le_exp.mpr (by gcongr; exact q.1.property)) hv.2
    (mul_nonneg (weight_pos _ _ _).le lpNorm_nonneg) (Real.exp_pos _).le


theorem regularized_uniform_ten {b σ : Coefficient} {γ : ℝ} {C L K a d : ℝ≥0}
    (h : HorizonBounds b σ γ T C L K a d) (hb : Measurable b) (hσ : Measurable σ)
    (φ : StateMollifier) (f : CTem) :
    ∃ M : ℝ, ∀ n : ℕ, ∀ hn : 0 < n, ∃ U : space P F 2 T 0 α.val,
      Mild (drift h hb) (diffusion h hσ φ hn) W α f U ∧
      PredictableField F (rep U) ∧
      ∀ t ≤ T, ∀ x : ℝ, MemLp (fun ω => rep U t ω x) 10 P ∧
        Real.exp (-α.val * |x|) * lpNorm (fun ω => rep U t ω x) 10 P ≤ M := by
  obtain ⟨M,hm⟩ := uniform_ten W α α f T C
  refine ⟨M,fun n hn => ?_⟩
  obtain ⟨U,hu,_⟩ := existsUnique_mild_horizon (drift h hb) (diffusion h hσ φ hn) W α f
  refine ⟨U,hu,predictable_rep U,fun t ht x => ?_⟩
  simpa [weight,neg_mul] using hm _ _ rfl rfl U hu (⟨t,ht⟩,x)

end SheTheorem.Picard
