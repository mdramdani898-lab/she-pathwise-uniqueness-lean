module
public import SheTheorem.WeakExistence.PicardWeighted

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {θ : ℝ}
    (B S : Source T) (W : WhiteNoise P F) (μ : PositiveExponent)
    (I : space P F 2 T 0 μ.val)

/-- Conjugate the same self-map by the change of time weight. -/
def discountedUpdate (θ : ℝ) (U : space P F 2 T θ μ.val) : space P F 2 T θ μ.val :=
  reweight θ (update (reweight 0 U) W μ.property.le B S I)

theorem update_distance (θ : ℝ) (U V : space P F 2 T 0 μ.val) (q : Site T) :
    ‖(reweight θ (update U W μ.property.le B S I)).val q -
      (reweight θ (update V W μ.property.le B S I)).val q‖ =
      weight θ μ.val q * ‖step B S W μ.property.le U q.1.property q.2 -
        step B S W μ.property.le V q.1.property q.2‖ := by
  rw [reweight_apply,reweight_apply,← smul_sub,update_apply,update_apply,
    add_sub_add_left_eq_sub,← smul_sub,smul_smul,← weight_ratio,
    norm_smul,Real.norm_eq_abs,abs_of_pos (weight_pos _ _ _)]

theorem contracting_discount (hθ : 0 < θ) (h : lipCost B S μ.val * k θ ≤ 1/4) :
    ContractingWith (1/2) (discountedUpdate B S W μ I θ) := by
  refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro U V
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  let J := discountedUpdate B S W μ I θ
  change ‖(J U).val - (J V).val‖ ≤ _
  apply lp.norm_le_of_forall_le (by positivity)
  intro q
  change ‖(J U).val q - (J V).val q‖ ≤ _
  unfold J discountedUpdate
  rw [update_distance]
  have he := discount_step B S (reweight 0 U) (reweight 0 V) W hθ μ.property.le q
  rw [reweight_roundtrip,reweight_roundtrip] at he
  have hsq := he.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  nlinarith only [hsq,norm_nonneg (U-V)]

theorem unique_fixed_horizon : ∃! U, update U W μ.property.le B S I = U := by
  obtain ⟨θ,hθ,h⟩ := exists_discount B S μ.val
  have hc := contracting_discount B S W μ I hθ h
  let X := hc.fixedPoint _
  have hx : discountedUpdate B S W μ I θ X = X := hc.fixedPoint_isFixedPt
  refine ⟨reweight 0 X,?_,fun V hv => ?_⟩
  · have e := congrArg (reweight 0) hx
    rwa [discountedUpdate,reweight_roundtrip] at e
  · have hv' : discountedUpdate B S W μ I θ (reweight θ V) = reweight θ V := by
      rw [discountedUpdate,reweight_roundtrip,hv]
    simpa only [reweight_roundtrip] using congrArg (reweight 0) (hc.fixedPoint_unique hv')

/-- Every finite horizon, with the same input white noise. Uniqueness is
in the weighted second-moment space, separately almost surely at each site. -/
theorem existsUnique_mild_horizon (f : CTem) :
    ∃! U : space P F 2 T 0 μ.val, Mild B S W μ f U := by
  obtain ⟨J,hj⟩ := initial_class P F f T μ 2
  obtain ⟨U,hU,hu⟩ := unique_fixed_horizon B S W μ J
  exact ⟨U,(mild_iff_fixed B S W μ f J U hj).mpr hU,fun V hv =>
    hu V ((mild_iff_fixed B S W μ f J V hj).mp hv)⟩

theorem regularized_horizon {b σ : Coefficient} {γ : ℝ}
    (h : ConditionHAt b σ γ) (hb : Measurable b) (hσ : Measurable σ)
    (φ : StateMollifier) {n : ℕ} (hn : 0 < n) (f : CTem) (T : ℝ≥0) :
    ∃ U : space P F 2 T 0 μ.val,
      PredictableField F (rep U) ∧
      (∀ x, (fun ω => rep U 0 ω x) =ᵐ[P] fun _ => f x) ∧
      let D : SolutionField Ω := fun t ω y => b (t,y,rep U t ω y)
      let G : SolutionField Ω := fun t ω y => regularizeState φ σ n (t,y,rep U t ω y)
      ∃ hg : PredictableField F G, ∀ t ≤ T, ∀ x : ℝ,
        (∀ᵐ ω ∂P, Integrable (integrand t x D ω) volume) ∧
        ∃ hd : HeatDomain P G 0 t x, (fun ω => rep U t ω x) =ᵐ[P] fun ω =>
          initial f t x + (driftValue t x D ω + stochasticConvolution W hg hd ω) := by
  obtain ⟨C,L,K,a,d,hbds⟩ := h.2 T
  let B := drift hbds hb
  let S := diffusion hbds hσ φ hn
  obtain ⟨U,hu,_⟩ := existsUnique_mild_horizon B S W μ f
  refine ⟨U,predictable_rep U,mild_initial B S W μ hu,S.predictable U,fun t ht x =>
    ⟨(B.deterministic_domain U μ.property.le ht x).1,S.domain U μ.property.le ht x,?_⟩⟩
  exact hu (⟨t,ht⟩,x)

end SheTheorem.Picard
