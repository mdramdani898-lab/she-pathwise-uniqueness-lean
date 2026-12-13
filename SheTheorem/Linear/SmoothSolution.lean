module
public import SheTheorem.Linear.SmoothNoise

@[expose] public section
open MeasureTheory Set Filter Topology Real Function
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear.Smooth
open WeightedConvolution

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a υ : ℝ}
    (W : WhiteNoise P F) (ε : ℝ≥0) (D : Data P F s t a)


def step (Y : Trial P F s t a) (hr : r ∈ Icc s t) : State P a :=
  evolve P D.positive.le (r-s) D.initial + drift D.positive.le D.rows s r +
    noise W ε D.β Y D.positive hr

/-- Equation (5) with the original data and a common driving W for all ε. -/
def Solves (Y : Trial P F s t a) : Prop :=
  ∀ r, ∀ hr : r ∈ Icc s t,
    IntegrableOn (driftAt D.positive.le D.rows r) (Ioc (s:ℝ) (r:ℝ)) ∧
      Y.state r = step W ε D Y hr

theorem step_start (Y : Trial P F s t a) (hs : s ≤ t) :
    step W ε D Y (r := s) ⟨le_rfl,hs⟩ = D.initial := by
  simp [step,drift,evolve_zero,noise]

theorem step_sub_le (Y Z : Trial P F s t a) (hr : r ∈ Icc s t) :
    ‖step W ε D Y hr - step W ε D Z hr‖ ≤ ‖Linear.noise W D.β (Y.diff Z) D.positive hr‖ := by
  rw [step,step,add_sub_add_left_eq_sub]
  exact noise_sub_le W ε D.β Y Z D.positive hr

theorem step_difference (Y Z : Trial P F s t a) (hυ : D.rate < υ) (hr : r ∈ Icc s t) :
    discount υ s r * ‖step W ε D Y hr - step W ε D Z hr‖^2 ≤ (Y.diff Z).size υ / 4 := by
  have h0 := D.rate_nonneg.trans hυ.le
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (step_sub_le W ε D Y Z hr) 2) (discount_pos _ _ _).le).trans ?_
  exact noise_discounted W D.β (Y.diff Z) D.positive hr hυ
    ((Y.diff Z).size_nonneg h0 (hr.1.trans hr.2)) (fun _ hq => (Y.diff Z).le_size h0 hq)

/-- The actual deterministic and Walsh outputs share a predictable field
on the open-left block, representing each deterministic time separately. -/
theorem step_version (Y : Trial P F s t a) :
    ∃ H : SolutionField Ω, PredictableField F H ∧ ∀ q : Ioc s t,
      Represents (step W ε D Y (Ioc_subset_Icc_self q.property)) (H q.val) := by
  obtain ⟨U,hU,hu⟩ := D.initial_version
  let V := version W ε D.β Y
  have hV : PredictableField F V := (predictable_sites W ε (D.β.predictable Y) s t).choose_spec.1
  refine ⟨fun q ω x => U q ω x + pointDrift D.forcing s q ω x + V q ω x,?_,fun q => ?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact (hU.add (predictable_drift D.pred s)).add hV
  exact ((hu _ q.property.1).add (D.drift_version q.property.2)).add
    (noise_rows W ε D.β Y D.positive (Ioc_subset_Icc_self q.property) q.property.1).agrees

/-- Lemma 2.21 for the smoothed equation, without a global bound on
the forcing at individual times. -/
theorem step_image (hυ : D.rate < υ) (Y : Trial P F s t a) :
    ∃ U : Block P F s t a υ, ∀ q : Ioc s t, U.val q =
      scale υ s q.val • step W ε D Y (Ioc_subset_Icc_self q.property) := by
  obtain ⟨H,hH,he⟩ := step_version W ε D Y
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
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (noise_le W ε D.β Y D.positive hq) 2) (discount_pos _ _ _).le).trans hn

def update (hυ : D.rate < υ) (U : Block P F s t a υ) : Block P F s t a υ :=
  (step_image W ε D hυ (U.lift D (D.rate_nonneg.trans hυ.le))).choose

theorem update_apply (hυ : D.rate < υ) (U : Block P F s t a υ) (q : Ioc s t) :
    (update W ε D hυ U).val q = scale υ s q.val •
      step W ε D (U.lift D (D.rate_nonneg.trans hυ.le)) (Ioc_subset_Icc_self q.property) :=
  (step_image W ε D hυ _).choose_spec q

theorem contracting_update (hυ : D.rate < υ) : ContractingWith (1/2) (update W ε D hυ) := by
  refine ⟨by norm_num,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro U V
  rw [Subtype.dist_eq,dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  apply lp.norm_le_of_forall_le (by positivity)
  intro q
  change ‖(update W ε D hυ U).val q - (update W ε D hυ V).val q‖ ≤ _
  rw [update_apply,update_apply,← smul_sub]
  apply le_of_sq_le_sq _ (by positivity)
  rw [scale_norm_sq,show (1/2 * dist U V)^2 = dist U V^2/4 by ring]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (step_sub_le W ε D _ _ _) 2) (discount_pos _ _ _).le).trans ?_
  exact noise_discounted W D.β _ D.positive _ hυ (sq_nonneg _)
    (fun _ hq => lift_diff D (D.rate_nonneg.trans hυ.le) U V hq)

/-- Existence for (5) in the original fixed-time classes, including the
degenerate block. No positivity is required of ξ, G or β. -/
theorem exists_solution : ∃ Y, Solves W ε D Y := by
  let υ := D.rate + 1
  have hυ : D.rate < υ := lt_add_one _
  let hc := contracting_update W ε D hυ
  let U := hc.fixedPoint _
  have he : update W ε D hυ U = U := hc.fixedPoint_isFixedPt
  have h0 := D.rate_nonneg.trans hυ.le
  refine ⟨U.lift D h0,fun r hr => ⟨(D.drift_mem hr.2).integrable (by norm_num),?_⟩⟩
  rcases hr.1.eq_or_lt with e|h
  · subst r
    rw [Block.lift_start,step_start W ε D _ hr.2]
  let q : Ioc s t := ⟨r,h,hr.2⟩
  have hz := update_apply W ε D hυ U q
  rw [he,← U.lift_smul D h0] at hz
  exact smul_right_injective _ (scale_pos _ _ _).ne' hz

def solution : Trial P F s t a := (exists_solution W ε D).choose

theorem solution_solves : Solves W ε D (solution W ε D) := (exists_solution W ε D).choose_spec

theorem solution_initial (hst : s ≤ t) : (solution W ε D).state s = D.initial :=
  ((solution_solves W ε D s ⟨le_rfl,hst⟩).2).trans (step_start W ε D _ hst)

theorem unique {Y Z : Trial P F s t a} (hy : Solves W ε D Y) (hz : Solves W ε D Z) :
    ∀ q ∈ Icc s t, Y.state q = Z.state q := by
  intro q hq
  let υ := a^2/4 + 4*(D.β.K:ℝ)^4 + 1
  have hυ : a^2/4 + 4*(D.β.K:ℝ)^4 < υ := lt_add_one _
  have h0 : 0 ≤ υ := by unfold υ; positivity
  let U := Y.diff Z
  have h : U.size υ ≤ U.size υ / 4 := by
    refine csSup_le ⟨_,q,hq,rfl⟩ ?_
    rintro _ ⟨r,hr,rfl⟩
    change discount υ s r * ‖Y.state r - Z.state r‖^2 ≤ _
    rw [(hy r hr).2,(hz r hr).2]
    exact step_difference W ε D Y Z hυ hr
  have hm : discount υ s q * ‖Y.state q - Z.state q‖^2 ≤ 0 :=
    (U.le_size h0 hq).trans (by linarith)
  have hn := nonpos_of_mul_nonpos_right hm (discount_pos _ _ _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (Y.state q - Z.state q)]))

end SheTheorem.Linear.Smooth
