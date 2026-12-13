module

public import SheTheorem.ConvolutionMoments
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard

abbrev Site (T : ℝ≥0) := Iic T × ℝ

def weight (θ μ : ℝ) {T : ℝ≥0} (q : Site T) : ℝ :=
  Real.exp (-θ * q.1.val / 2 - μ * |q.2|)

theorem weight_pos (θ μ : ℝ) {T : ℝ≥0} (q : Site T) : 0 < weight θ μ q := Real.exp_pos _

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ≥0} {θ μ : ℝ}

abbrev Ambient (P : Measure Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : ℝ≥0) :=
  lp (fun _ : Site T => Lp ℝ p P) ∞

/-- The image of predictable fields under the weighted evaluation map. The
exceptional set is allowed to depend on the deterministic observation site. -/
def space (P : Measure Ω) (F : Filtration ℝ≥0 m) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : ℝ≥0) (θ μ : ℝ) : Submodule ℝ (Ambient P p T) where
  carrier := {u | ∃ H : SolutionField Ω, PredictableField F H ∧
    ∀ q : Site T, (u q : Ω → ℝ) =ᵐ[P] fun ω => weight θ μ q * H q.1 ω q.2}
  zero_mem' := by
    refine ⟨fun _ _ _ => 0, ?_, fun q => ?_⟩
    · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
      exact measurable_const
    · simp only [mul_zero]; exact Lp.coeFn_zero ℝ p P
  add_mem' := by
    rintro u v ⟨H,hH,hu⟩ ⟨G,hG,hv⟩
    refine ⟨fun t ω x => H t ω x + G t ω x, ?_, fun q => ?_⟩
    · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
      exact hH.add hG
    · change (u q + v q : Lp ℝ p P) =ᵐ[P] _
      filter_upwards [Lp.coeFn_add (u q) (v q), hu q, hv q] with ω e e₁ e₂
      simp only [e, Pi.add_apply, e₁, e₂, mul_add]
  smul_mem' := by
    rintro c u ⟨H,hH,hu⟩
    refine ⟨fun t ω x => c * H t ω x, ?_, fun q => ?_⟩
    · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
      exact measurable_const.mul hH
    · change (c • u q : Lp ℝ p P) =ᵐ[P] _
      filter_upwards [Lp.coeFn_smul c (u q), hu q] with ω e e₁
      simp only [e, Pi.smul_apply, smul_eq_mul, e₁, mul_left_comm c]

/-- The same geometric approximation works at every point, without taking
an uncountable intersection of probability-one events. -/
theorem closed_space (P : Measure Ω) (F : Filtration ℝ≥0 m) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : ℝ≥0) (θ μ : ℝ) : IsClosed (space P F p T θ μ : Set (Ambient P p T)) := by
  apply isClosed_of_closure_subset
  intro u hu
  choose v hv hd using fun n : ℕ => Metric.mem_closure_iff.mp hu ((1/2 : ℝ)^n) (by positivity)
  change ∀ n, ∃ H : SolutionField Ω, PredictableField F H ∧
    ∀ q : Site T, (v n q : Ω → ℝ) =ᵐ[P] fun ω => weight θ μ q * H q.1 ω q.2 at hv
  choose H hH he using hv
  let G : SolutionField Ω := fun t ω x => limsup (fun n => H n t ω x) atTop
  refine ⟨G, ?_, fun q => ?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact Measurable.limsup (fun n => hH n)
  let d (n : ℕ) := v n q - u q
  have hs : Summable (fun n => ‖d n‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ summable_geometric_two
    intro n
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (v n - u) q).trans
      (by rw [← dist_eq_norm, dist_comm]; exact (hd n).le)
  have ha := Lp.hasSum_coeFn_tsum (f := d) (tsum_eNorm_ne_top_iff_summable_norm.mpr hs)
  filter_upwards [ha, ae_all_iff.mpr (fun n => he n q),
    ae_all_iff.mpr (fun n => Lp.coeFn_sub (v n q) (u q))] with ω haω hω hsub
  have hdω : Tendsto (fun n => weight θ μ q * H n q.1 ω q.2 - u q ω) atTop (𝓝 0) := by
    apply haω.summable.tendsto_atTop_zero.congr
    intro n; simp only [d, hsub n, Pi.sub_apply, hω n]
  have hw := (weight_pos θ μ q).ne'
  have hlim : Tendsto (fun n => H n q.1 ω q.2) atTop (𝓝 (u q ω / weight θ μ q)) := by
    simpa only [sub_add_cancel, zero_add, mul_div_cancel_left₀ _ hw] using
      (hdω.add_const (u q ω)).div_const (weight θ μ q)
  unfold G
  rw [hlim.limsup_eq, mul_div_cancel₀ _ hw]

instance : CompleteSpace (space P F p T θ μ) :=
  (closed_space P F p T θ μ).completeSpace_coe

/-- A jointly predictable representative on the full time axis, used only on [0,T]. -/
def rep (U : space P F p T θ μ) : SolutionField Ω := U.property.choose

theorem predictable_rep (U : space P F p T θ μ) : PredictableField F (rep U) :=
  U.property.choose_spec.1

theorem rep_ae (U : space P F p T θ μ) (q : Site T) :
    (U.val q : Ω → ℝ) =ᵐ[P] fun ω => weight θ μ q * rep U q.1 ω q.2 :=
  U.property.choose_spec.2 q

theorem eq_iff_rep_ae (U V : space P F p T θ μ) :
    U = V ↔ ∀ q : Site T,
      (fun ω => rep U q.1 ω q.2) =ᵐ[P] fun ω => rep V q.1 ω q.2 := by
  constructor
  · rintro rfl q
    exact Filter.EventuallyEq.rfl
  · intro h
    apply Subtype.ext
    apply lp.ext
    funext q
    apply Lp.ext
    filter_upwards [rep_ae U q, rep_ae V q, h q] with ω h₁ h₂ h₃
    exact h₁.trans ((congrArg (weight θ μ q * ·) h₃).trans h₂.symm)

theorem memLp_rep (U : space P F p T θ μ) (q : Site T) :
    MemLp (fun ω => rep U q.1 ω q.2) p P := by
  have h := (Lp.memLp (U.val q)).const_mul (weight θ μ q)⁻¹
  apply h.ae_eq
  filter_upwards [rep_ae U q] with ω hω
  rw [hω, inv_mul_cancel_left₀ (weight_pos θ μ q).ne']

/-- Any predictable field satisfying the weighted pointwise norm bound has
a class in the space. In particular no path continuity is required. -/
theorem exists_class {H : SolutionField Ω} (hH : PredictableField F H)
    (hm : ∀ q : Site T, MemLp (fun ω => H q.1 ω q.2) p P)
    {D : ℝ} (hb : ∀ q : Site T, weight θ μ q * ‖(hm q).toLp _‖ ≤ D) :
    ∃ U : space P F p T θ μ, ∀ q : Site T,
      (fun ω => rep U q.1 ω q.2) =ᵐ[P] fun ω => H q.1 ω q.2 := by
  let v (q : Site T) := weight θ μ q • (hm q).toLp _
  have hv : Memℓp v ∞ := by
    apply memℓp_infty
    refine ⟨D, ?_⟩
    rintro _ ⟨q,rfl⟩
    simpa only [v, norm_smul, Real.norm_eq_abs, abs_of_pos (weight_pos θ μ q)] using hb q
  have he (q : Site T) : (v q : Ω → ℝ) =ᵐ[P] fun ω => weight θ μ q * H q.1 ω q.2 := by
    filter_upwards [Lp.coeFn_smul (weight θ μ q) ((hm q).toLp _), (hm q).coeFn_toLp]
      with ω h₁ h₂
    simp only [v, h₁, Pi.smul_apply, smul_eq_mul, h₂]
  let U : space P F p T θ μ := ⟨⟨v,hv⟩,H,hH,he⟩
  refine ⟨U, fun q => ?_⟩
  filter_upwards [rep_ae U q, he q] with ω h₁ h₂
  exact mul_left_cancel₀ (weight_pos θ μ q).ne' (h₁.symm.trans h₂)

theorem norm_eq (U : space P F p T θ μ) :
    ‖U‖ = ⨆ q : Site T, weight θ μ q * ‖(memLp_rep U q).toLp _‖ := by
  refine (lp.norm_eq_ciSup U.val).trans (congrArg sSup (congrArg Set.range (funext fun q => ?_)))
  have e : U.val q = weight θ μ q • (memLp_rep U q).toLp _ := by
    apply Lp.ext
    filter_upwards [rep_ae U q, Lp.coeFn_smul (weight θ μ q) ((memLp_rep U q).toLp _),
      (memLp_rep U q).coeFn_toLp] with ω h₁ h₂ h₃
    simp only [h₁, h₂, Pi.smul_apply, smul_eq_mul, h₃]
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (weight_pos θ μ q)]

theorem pointwise_difference_sq (U V : space P F 2 T θ μ) (q : Site T) :
    weight θ μ q ^ 2 * (∫ ω, (rep U q.1 ω q.2 - rep V q.1 ω q.2)^2 ∂P) =
      ‖U.val q - V.val q‖ ^ 2 := by
  rw [← integral_const_mul, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (U.val q) (V.val q), rep_ae U q, rep_ae V q] with ω e eu ev
  simp only [e, Pi.sub_apply, eu, ev]
  simp [sq]
  ring

theorem pointwise_difference_le (U V : space P F 2 T 0 μ) (q : Site T) :
    (∫ ω, (rep U q.1 ω q.2 - rep V q.1 ω q.2)^2 ∂P) ≤
      ‖U - V‖^2 * Real.exp (2*μ*|q.2|) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm ENNReal.top_ne_zero
    (U.val - V.val) q) 2
  change ‖U.val q - V.val q‖ ^ 2 ≤ ‖U - V‖ ^ 2 at h
  rw [← pointwise_difference_sq, weight, neg_zero, zero_mul, zero_div, zero_sub,
    sq (Real.exp _), ← Real.exp_add, ← neg_add, Real.exp_neg, inv_mul_eq_div] at h
  rw [mul_assoc, two_mul]
  exact (div_le_iff₀ (Real.exp_pos _)).mp h

theorem pointwise_le (U : space P F 2 T 0 μ) (q : Site T) :
    (∫ ω, (rep U q.1 ω q.2)^2 ∂P) ≤ ‖U‖^2 * Real.exp (2*μ*|q.2|) := by
  have h := pointwise_difference_le U 0 q
  have hz : (fun ω => rep (0 : space P F 2 T 0 μ) q.1 ω q.2) =ᵐ[P] 0 := by
    filter_upwards [rep_ae (0 : space P F 2 T 0 μ) q, Lp.coeFn_zero ℝ 2 P] with ω he he'
    exact (mul_eq_zero.mp (he.symm.trans he')).resolve_left (weight_pos _ _ _).ne'
  rw [sub_zero] at h
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h
  filter_upwards [hz] with ω hω
  simp [hω]

end SheTheorem.Picard
