module
public import SheTheorem.WeakExistence.PicardImage
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section
open MeasureTheory Set Filter Topology Function
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {T : ℝ≥0}
    (B S : Source T) (W : WhiteNoise P F) (μ : PositiveExponent)

theorem contracting_update
    (hT : ∀ t : ℝ, 0 ≤ t → t ≤ T → factor μ.val B.lip S.lip t ≤ 1/4)
    (I : space P F 2 T 0 μ.val) :
    ContractingWith (1/2) (fun U => update U W μ.property.le B S I) := by
  refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro U V
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  change ‖(update U W μ.property.le B S I).val -
    (update V W μ.property.le B S I).val‖ ≤ _
  apply lp.norm_le_of_forall_le (by positivity)
  intro q
  change ‖(update U W μ.property.le B S I).val q - (update V W μ.property.le B S I).val q‖ ≤ _
  rw [update_apply, update_apply,add_sub_add_left_eq_sub, ← smul_sub,
    norm_smul,Real.norm_eq_abs,abs_of_pos (weight_pos _ _ _)]
  simpa [weight,neg_mul] using
    step_short B S W μ.property.le hT U V q.1.property q.2

theorem unique_fixed_point
    (hT : ∀ t : ℝ, 0 ≤ t → t ≤ T → factor μ.val B.lip S.lip t ≤ 1/4)
    (I : space P F 2 T 0 μ.val) :
    ∃! U, update U W μ.property.le B S I = U := by
  have hc := contracting_update B S W μ hT I
  exact ⟨hc.fixedPoint _,hc.fixedPoint_isFixedPt,fun _ hx => hc.fixedPoint_unique hx⟩

/-- Mild identity separately at every site. The right side uses the actual
Lebesgue and white-noise integrals of the coefficients of the same representative. -/
def Mild (f : CTem) (U : space P F 2 T 0 μ.val) : Prop :=
  ∀ q : Site T, (fun ω => rep U q.1 ω q.2) =ᵐ[P] fun ω =>
    initial f q.1 q.2 + (driftValue q.1 q.2 (B.field U) ω + S.Y U W μ.property.le q ω)

theorem mild_iff_fixed (f : CTem) (I U : space P F 2 T 0 μ.val)
    (hi : ∀ q : Site T, (fun ω => rep I q.1 ω q.2) =ᵐ[P] fun _ => initial f q.1 q.2) :
    Mild B S W μ f U ↔ update U W μ.property.le B S I = U := by
  rw [eq_iff_rep_ae]
  have h (q : Site T) :
      (fun ω => rep (update U W μ.property.le B S I) q.1 ω q.2) =ᵐ[P] fun ω =>
        initial f q.1 q.2 + (driftValue q.1 q.2 (B.field U) ω + S.Y U W μ.property.le q ω) := by
    have hv := rep_ae (update U W μ.property.le B S I) q
    rw [update_apply] at hv
    let D := B.deterministic U μ.property.le q.1.property q.2
    let N := S.Y U W μ.property.le q
    let w := weight 0 μ.val q
    change (⇑(I.val q + w • (D + N))) =ᵐ[P] _ at hv
    have hd : (D : Ω → ℝ) =ᵐ[P] driftValue q.1 q.2 (B.field U) :=
      (B.deterministic_domain U μ.property.le q.1.property q.2).2.coeFn_toLp
    filter_upwards [hv, Lp.coeFn_add (I.val q) (w • (D + N)), Lp.coeFn_smul w (D + N),
      Lp.coeFn_add D N, hd, rep_ae I q, hi q] with ω ha hb hc he hf hg hh
    apply mul_left_cancel₀ (weight_pos 0 μ.val q).ne'
    rw [← ha,hb,Pi.add_apply,hc,Pi.smul_apply,smul_eq_mul,he,Pi.add_apply,hf,hg,hh]
    exact (mul_add _ _ _).symm
  exact ⟨fun hm q => (h q).trans (hm q).symm, fun hu q => (hu q).symm.trans (h q)⟩

theorem existsUnique_mild (f : CTem)
    (hT : ∀ t : ℝ, 0 ≤ t → t ≤ T → factor μ.val B.lip S.lip t ≤ 1/4) :
    ∃! U : space P F 2 T 0 μ.val, Mild B S W μ f U := by
  obtain ⟨I,hi⟩ := initial_class P F f T μ 2
  obtain ⟨U,hU,hu⟩ := unique_fixed_point B S W μ hT I
  exact ⟨U, (mild_iff_fixed B S W μ f I U hi).mpr hU, fun V hv =>
    hu V ((mild_iff_fixed B S W μ f I V hi).mp hv)⟩

theorem exists_short_mild (f : CTem) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℝ≥0, ∀ hR : R ≤ T, (R:ℝ) ≤ δ →
      ∃! U : space P F 2 R 0 μ.val, Mild (B.restrict hR) (S.restrict hR) W μ f U := by
  obtain ⟨δ,hδ,h⟩ := factor_small μ.val B.lip S.lip
  exact ⟨δ,hδ, fun R hR hd => existsUnique_mild (B.restrict hR) (S.restrict hR) W μ f
    (fun t ht ht' => h t ht (ht'.trans hd))⟩

theorem mild_initial {f : CTem} {U : space P F 2 T 0 μ.val}
    (h : Mild B S W μ f U) (x : ℝ) :
    (fun ω => rep U 0 ω x) =ᵐ[P] fun _ => f x := by
  let q : Site T := (⟨0,by simp⟩,x)
  have hk (z : Plane) : convolutionKernel 0 x z = 0 :=
    ite_eq_right fun hz => lt_asymm hz.1 hz.2
  have hn : S.Y U W μ.property.le q = 0 := by
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [Source.Y,Source.noise,norm_sq_stochasticConvolution]
    simp [q,heatEnergyDensity,delayedConvolutionKernel,hk]
  have he := h q
  rw [hn] at he
  filter_upwards [he,Lp.coeFn_zero ℝ 2 P] with ω e ez
  simpa [q,ez,driftValue,integrand,hk] using e

/-- The actual clipped-then-mollified coefficient. The common exponent is
fixed before the original horizon. The small window may depend on n. -/
theorem regularized_short {b σ : Coefficient} {γ : ℝ}
    (h : ConditionHAt b σ γ) (hb : Measurable b) (hσ : Measurable σ)
    (φ : StateMollifier) {n : ℕ} (hn : 0 < n) (f : CTem) (T : ℝ≥0) :
    ∃ (δ : ℝ) (_ : 0 < δ), ∀ R : ℝ≥0, R ≤ T → (R:ℝ) ≤ δ →
      ∃ B S : Source R, B.f = b ∧ S.f = regularizeState φ σ n ∧
        ∃! U : space P F 2 R 0 μ.val, Mild B S W μ f U := by
  obtain ⟨C,L,K,a,d,hbds⟩ := h.2 T
  obtain ⟨δ,hδ,hsol⟩ := exists_short_mild (drift hbds hb) (diffusion hbds hσ φ hn) W μ f
  exact ⟨δ,hδ, fun R hR hd => ⟨(drift hbds hb).restrict hR,
    (diffusion hbds hσ φ hn).restrict hR, rfl, rfl, hsol R hR hd⟩⟩

/-- A positive horizon, with the raw coefficients displayed and both
integration domains certified. Each observation has its own a.s. identity. -/
theorem regularized_solution {b σ : Coefficient} {γ : ℝ}
    (h : ConditionHAt b σ γ) (hb : Measurable b) (hσ : Measurable σ)
    (φ : StateMollifier) {n : ℕ} (hn : 0 < n) (f : CTem) :
    ∃ R : ℝ≥0, 0 < R ∧ ∃ U : space P F 2 R 0 μ.val,
      PredictableField F (rep U) ∧
      (∀ x, (fun ω => rep U 0 ω x) =ᵐ[P] fun _ => f x) ∧
      let D : SolutionField Ω := fun t ω y => b (t,y,rep U t ω y)
      let G : SolutionField Ω := fun t ω y => regularizeState φ σ n (t,y,rep U t ω y)
      ∃ hg : PredictableField F G, ∀ t ≤ R, ∀ x : ℝ,
        (∀ᵐ ω ∂P, Integrable (integrand t x D ω) volume) ∧
        ∃ hd : HeatDomain P G 0 t x, (fun ω => rep U t ω x) =ᵐ[P] fun ω =>
          initial f t x + (driftValue t x D ω + stochasticConvolution W hg hd ω) := by
  obtain ⟨δ,hδ,hR⟩ := regularized_short W μ h hb hσ φ hn f 1
  let R := min (1:ℝ≥0) δ.toNNReal
  have hr : 0 < R := lt_min zero_lt_one (Real.toNNReal_pos.mpr hδ)
  have hr' : (R:ℝ) ≤ δ := by
    have e : (R:ℝ) ≤ (δ.toNNReal : ℝ) := min_le_right _ _
    rwa [Real.coe_toNNReal _ hδ.le] at e
  obtain ⟨B,S,eb,es,U,hu,_⟩ := hR R (min_le_left _ _) hr'
  refine ⟨R,hr,U,predictable_rep U,mild_initial B S W μ hu,?_⟩
  dsimp only
  rw [← eb,← es]
  refine ⟨S.predictable U,fun t ht x =>
    ⟨(B.deterministic_domain U μ.property.le ht x).1, S.domain U μ.property.le ht x,?_⟩⟩
  exact hu (⟨t,ht⟩,x)

end SheTheorem.Picard
