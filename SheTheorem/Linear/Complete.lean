module
public import SheTheorem.Linear.Signed
public import SheTheorem.WeakExistence.PicardFixedPoint

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear
open WeightedConvolution

/-- A fixed geometric approximation works without any uniform exceptional set. -/
theorem scalar_limit {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {V : ℕ → Lp ℝ 2 μ} {X : Lp ℝ 2 μ} {f : ℕ → α → ℝ}
    (h : Summable (fun n => ‖V n - X‖)) (he : ∀ n, (V n : α → ℝ) =ᵐ[μ] f n) :
    (X : α → ℝ) =ᵐ[μ] fun z => limsup (fun n => f n z) atTop := by
  have ha := Lp.hasSum_coeFn_tsum (f := fun n => V n - X)
    (tsum_eNorm_ne_top_iff_summable_norm.mpr h)
  filter_upwards [ha,ae_all_iff.mpr he,ae_all_iff.mpr (fun n => Lp.coeFn_sub (V n) X)]
    with z hz hv hs
  have ht : Tendsto (fun n => f n z) atTop (𝓝 (X z)) := by
    simpa only [hs,Pi.sub_apply,hv,sub_add_cancel,zero_add] using
      hz.summable.tendsto_atTop_zero.add_const (X z)
  exact ht.limsup_eq.symm

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a υ : ℝ}

/-- Two applications of scalar/Bochner summability recover a real field at
each fixed time, in the order P-a.e. sample then ρ-a.e. spatial point. -/
theorem state_limit {V : ℕ → State P a} {X : State P a} {f : ℕ → Ω → ℝ → ℝ}
    (h : Summable (fun n => ‖V n - X‖)) (he : ∀ n, Represents (V n) (f n)) :
    Represents X (fun ω x => limsup (fun n => f n ω x) atTop) := by
  have ha := summable_norm_of_tsum_eLpNorm_ne_top (μ := P) (p := 2)
    (by norm_num) (f := fun n => ⇑(V n - X : State P a))
    (by simpa only [Lp.eNorm_def] using
      (tsum_eNorm_ne_top_iff_summable_norm.mpr h))
  filter_upwards [ha,ae_all_iff.mpr he,ae_all_iff.mpr (fun n => Lp.coeFn_sub (V n) X)]
    with ω hw hv hs
  exact scalar_limit (V := fun n => V n ω) (by simpa only [hs,Pi.sub_apply] using hw) hv

/-- The left endpoint is handled separately in the F_s-measurable class.
The remaining coordinates have exactly the weighted supremum metric. -/
abbrev Ambient (P : Measure Ω) (s t : ℝ≥0) (a : ℝ) :=
  lp (fun _ : Ioc s t => State P a) ∞

def scale (υ : ℝ) (s r : ℝ≥0) := √(discount υ s r)

theorem scale_pos (υ : ℝ) (s r : ℝ≥0) : 0 < scale υ s r :=
  Real.sqrt_pos.mpr (discount_pos _ _ _)

def read (υ : ℝ) (u : Ambient P s t a) (q : Ioc s t) : State P a :=
  (scale υ s q.val)⁻¹ • u q

def image (P : Measure Ω) (F : Filtration ℝ≥0 m) (s t : ℝ≥0) (a υ : ℝ) :
    Set (Ambient P s t a) := {u | ∃ H : SolutionField Ω, PredictableField F H ∧
      ∀ q : Ioc s t, Represents (read υ u q) (H q.val)}

theorem closed_image (P : Measure Ω) (F : Filtration ℝ≥0 m) (s t : ℝ≥0) (a υ : ℝ) :
    IsClosed (image P F s t a υ) := by
  apply isClosed_of_closure_subset
  intro u hu
  choose v hv hd using fun n : ℕ => Metric.mem_closure_iff.mp hu ((1/2 : ℝ)^n) (by positivity)
  change ∀ n, ∃ H : SolutionField Ω, PredictableField F H ∧
    ∀ q : Ioc s t, Represents (read υ (v n) q) (H q.val) at hv
  choose H hH he using hv
  refine ⟨fun t ω x => limsup (fun n => H n t ω x) atTop,?_,fun q => ?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact Measurable.limsup hH
  apply state_limit (V := fun n => read υ (v n) q) (f := fun n => H n q.val) _ (fun n => he n q)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    (summable_geometric_two.mul_left ‖(scale υ s q.val)⁻¹‖)
  intro n
  rw [read,read,← smul_sub,norm_smul]
  exact mul_le_mul_of_nonneg_left
    ((lp.norm_apply_le_norm ENNReal.top_ne_zero (v n - u) q).trans
      (by rw [← dist_eq_norm,dist_comm]; exact (hd n).le)) (norm_nonneg _)

abbrev Block (P : Measure Ω) (F : Filtration ℝ≥0 m) (s t : ℝ≥0) (a υ : ℝ) :=
  ↥(image P F s t a υ)

instance : CompleteSpace (Block P F s t a υ) := (closed_image P F s t a υ).completeSpace_coe

theorem realize {H : SolutionField Ω} (hp : PredictableField F H)
    (Y : Ioc s t → State P a) (he : ∀ q, Represents (Y q) (H q.val))
    (hb : ∃ C : ℝ, ∀ q, scale υ s q.val * ‖Y q‖ ≤ C) :
    ∃ U : Block P F s t a υ, ∀ q, U.val q = scale υ s q.val • Y q := by
  let v (q : Ioc s t) := scale υ s q.val • Y q
  have hv : Memℓp v ∞ := by
    apply memℓp_infty
    obtain ⟨C,hC⟩ := hb
    refine ⟨C,?_⟩
    rintro _ ⟨q,rfl⟩
    simpa only [v,norm_smul,Real.norm_eq_abs,abs_of_pos (scale_pos _ _ _)] using hC q
  refine ⟨⟨⟨v,hv⟩,H,hp,fun q => ?_⟩,fun _ => rfl⟩
  change Represents ((scale υ s q.val)⁻¹ • scale υ s q.val • Y q) _
  rw [inv_smul_smul₀ (scale_pos _ _ _).ne']
  exact he q

instance : Nonempty (Block P F s t a υ) := by
  let H : SolutionField Ω := fun _ _ _ => 0
  have hp : PredictableField F H := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact measurable_const
  obtain ⟨u,_⟩ := realize hp (fun _ : Ioc s t => (0 : State P a)) (υ := υ)
    (fun _ => by
      filter_upwards [Lp.coeFn_zero (Space a) 2 P] with ω hw
      rw [hw,Pi.zero_apply]
      exact Lp.coeFn_zero ℝ 2 (spatialMeasure a)) ⟨0,by simp⟩
  exact ⟨u⟩

theorem scale_le (hυ : 0 ≤ υ) (hs : s ≤ r) : scale υ s r ≤ 1 := by
  apply Real.sqrt_le_one.mpr
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hυ (sub_nonneg.mpr hs)))

theorem scale_anti (hυ : 0 ≤ υ) (ht : r ≤ t) : scale υ s t ≤ scale υ s r :=
  Real.sqrt_le_sqrt (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (show (r:ℝ) ≤ t from ht) _) hυ)))

namespace Block
variable (U : Block P F s t a υ) (D : Data P F s t a)

theorem read_bound (hυ : 0 ≤ υ) (q : Ioc s t) :
    ‖read υ U.val q‖ ≤ (scale υ s t)⁻¹ * ‖U.val‖ := by
  rw [read,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (scale_pos _ _ _))]
  exact mul_le_mul (inv_anti₀ (scale_pos _ _ _) (scale_anti hυ q.property.2))
    (lp.norm_apply_le_norm ENNReal.top_ne_zero U.val q) (norm_nonneg _)
      (inv_pos.mpr (scale_pos _ _ _)).le

def lift (hυ : 0 ≤ υ) : Trial P F s t a where
  field := U.property.choose
  pred := U.property.choose_spec.1
  state q := if hq : q ∈ Ioc s t then read υ U.val ⟨q,hq⟩ else D.initial
  past := by simpa using D.past
  repr q hq := by rw [dite_eq_left hq]; exact U.property.choose_spec.2 ⟨q,hq⟩
  bounded := by
    refine ⟨max (((scale υ s t)⁻¹ * ‖U.val‖)^2) (‖D.initial‖^2),fun q _ => ?_⟩
    split
    · next h => exact le_max_of_le_left (pow_le_pow_left₀ (norm_nonneg _)
        (U.read_bound hυ ⟨q,h⟩) 2)
    · exact le_max_right _ _

@[simp] theorem lift_start (hυ : 0 ≤ υ) : (U.lift D hυ).state s = D.initial := by simp [lift]

theorem lift_smul (hυ : 0 ≤ υ) (q : Ioc s t) :
    scale υ s q.val • (U.lift D hυ).state q.val = U.val q := by
  simp only [lift,dite_eq_left q.property,read,smul_inv_smul₀ (scale_pos _ _ _).ne']

end Block
end SheTheorem.Linear
