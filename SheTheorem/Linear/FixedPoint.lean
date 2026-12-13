module
public import SheTheorem.Linear.Forcing

@[expose] public section
open MeasureTheory Set Filter Topology Real Function
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear
open WeightedConvolution

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a υ : ℝ}
    (W : WhiteNoise P F) (D : Data P F s t a)

def Data.rate (D : Data P F s t a) := a^2/4 + 4*(D.β.K:ℝ)^4

omit [IsProbabilityMeasure P] in
theorem Data.rate_nonneg (D : Data P F s t a) : 0 ≤ D.rate := by
  unfold rate
  positivity

omit [IsProbabilityMeasure P] in
theorem scale_norm_sq (υ : ℝ) (s r : ℝ≥0) (X : State P a) :
    ‖scale υ s r • X‖^2 = discount υ s r * ‖X‖^2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (scale_pos _ _ _),mul_pow,scale,
    Real.sq_sqrt (discount_pos _ _ _).le]

/-- The actual deterministic and Walsh outputs share a predictable field
on the open-left block, representing each deterministic time separately. -/
theorem step_version (Y : Trial P F s t a) :
    ∃ H : SolutionField Ω, PredictableField F H ∧ ∀ q : Ioc s t,
      Represents (step W D Y (Ioc_subset_Icc_self q.property)) (H q.val) := by
  obtain ⟨U,hU,hu⟩ := D.initial_version
  obtain ⟨V,hV,hv⟩ := predictable_convolution W (D.β.predictable Y) s t D.positive.le
  refine ⟨fun q ω x => U q ω x + pointDrift D.forcing s q ω x + V q ω x,?_,fun q => ?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact (hU.add (predictable_drift D.pred s)).add hV
  exact ((hu _ q.property.1).add (D.drift_version q.property.2)).add
    (hv _ q.property (D.β.finite Y D.positive (Ioc_subset_Icc_self q.property)))

/-- Lemma 2.21 for the white-noise equation, without a global bound on
the forcing at individual times. -/
theorem step_image (hυ : D.rate < υ) (Y : Trial P F s t a) :
    ∃ U : Block P F s t a υ, ∀ q : Ioc s t, U.val q =
      scale υ s q.val • step W D Y (Ioc_subset_Icc_self q.property) := by
  obtain ⟨H,hH,he⟩ := step_version W D Y
  apply realize hH _ he
  obtain ⟨C,hC⟩ := D.forcing_bound
  refine ⟨C + √(Y.size υ/4),fun q => ?_⟩
  have h0 := D.rate_nonneg.trans hυ.le
  have hq := Ioc_subset_Icc_self q.property
  have hn := noise_discounted W D.β Y D.positive hq hυ
    (Y.size_nonneg h0 (hq.1.trans hq.2)) (fun _ hx => Y.le_size h0 hx)
  rw [step]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (scale_pos _ _ _).le).trans ?_
  rw [mul_add]
  refine add_le_add ((mul_le_of_le_one_left (norm_nonneg _)
    (scale_le h0 hq.1)).trans (hC _ hq.2)) ?_
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,scale,Real.sq_sqrt (discount_pos _ _ _).le]
  exact hn

def update (hυ : D.rate < υ) (U : Block P F s t a υ) : Block P F s t a υ :=
  (step_image W D hυ (U.lift D (D.rate_nonneg.trans hυ.le))).choose

theorem update_apply (hυ : D.rate < υ) (U : Block P F s t a υ) (q : Ioc s t) :
    (update W D hυ U).val q = scale υ s q.val •
      step W D (U.lift D (D.rate_nonneg.trans hυ.le)) (Ioc_subset_Icc_self q.property) :=
  (step_image W D hυ _).choose_spec q

omit [IsProbabilityMeasure P] in
theorem lift_diff (h0 : 0 ≤ υ) (U V : Block P F s t a υ) (hr : r ∈ Icc s t) :
    discount υ s r * ‖((U.lift D h0).diff (V.lift D h0)).state r‖^2 ≤ dist U V ^ 2 := by
  rcases hr.1.eq_or_lt with e|h
  · subst r
    simp only [Trial.diff,Block.lift_start,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,mul_zero]
    exact sq_nonneg _
  let q : Ioc s t := ⟨r,h,hr.2⟩
  change discount υ s q.val * ‖(U.lift D h0).state q.val - (V.lift D h0).state q.val‖^2 ≤ _
  rw [← scale_norm_sq,smul_sub,U.lift_smul,V.lift_smul,Subtype.dist_eq,dist_eq_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm ENNReal.top_ne_zero
    (U.val-V.val) q) 2

theorem contracting_update (hυ : D.rate < υ) : ContractingWith (1/2) (update W D hυ) := by
  refine ⟨by norm_num,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro U V
  rw [Subtype.dist_eq,dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  apply lp.norm_le_of_forall_le (by positivity)
  intro q
  change ‖(update W D hυ U).val q - (update W D hυ V).val q‖ ≤ _
  rw [update_apply,update_apply,← smul_sub]
  apply le_of_sq_le_sq _ (by positivity)
  rw [scale_norm_sq,step_sub,show (1/2 * dist U V)^2 = dist U V^2/4 by ring]
  exact noise_discounted W D.β _ D.positive _ hυ (sq_nonneg _)
    (fun _ hq => lift_diff D (D.rate_nonneg.trans hυ.le) U V hq)

/-- Existence for (4) in the original fixed-time classes, including the
degenerate block. No positivity is required of ξ, G or β. -/
theorem exists_solution : ∃ Y, Solves W D Y := by
  let υ := D.rate + 1
  have hυ : D.rate < υ := lt_add_one _
  let hc := contracting_update W D hυ
  let U := hc.fixedPoint _
  have he : update W D hυ U = U := hc.fixedPoint_isFixedPt
  have h0 := D.rate_nonneg.trans hυ.le
  refine ⟨U.lift D h0,solves_iff.mpr fun r hr => ?_⟩
  rcases hr.1.eq_or_lt with e|h
  · subst r
    rw [Block.lift_start,step_start W _ D hr.2]
  let q : Ioc s t := ⟨r,h,hr.2⟩
  have hz := update_apply W D hυ U q
  rw [he,← U.lift_smul D h0] at hz
  exact smul_right_injective _ (scale_pos _ _ _).ne' hz

def solution : Trial P F s t a := (exists_solution W D).choose

theorem solution_solves : Solves W D (solution W D) := (exists_solution W D).choose_spec

theorem solution_initial (hst : s ≤ t) : (solution W D).state s = D.initial :=
  ((solution_solves W D s ⟨le_rfl,hst⟩).2).trans (step_start W _ D hst)

/-- The representative is chosen only once. All other solutions of the
same equation agree as L²(P;Hρ) classes at every fixed time. -/
theorem solution_unique {Y : Trial P F s t a} (hY : Solves W D Y) :
    ∀ r ∈ Icc s t, Y.state r = (solution W D).state r :=
  hY.unique (solution_solves W D)

/-- Both signed equations now have actual solutions on this probability
space, with the unchanged multiplier and the same noise. -/
theorem signed_solutions :
    Solves W (D.absolute.diff D) ((solution W D.absolute).diff (solution W D)) ∧
    Solves W (D.absolute.plus D) ((solution W D.absolute).plus (solution W D)) :=
  (solution_solves W D).signed (solution_solves W D.absolute)

end SheTheorem.Linear
