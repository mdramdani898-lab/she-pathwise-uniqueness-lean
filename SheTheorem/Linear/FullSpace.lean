module
public import SheTheorem.Linear.FixedPoint

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear
open WeightedConvolution
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a υ : ℝ}

/-- The same closed image used by the fixed point, as a real submodule. -/
def tailSpace (P : Measure Ω) (F : Filtration ℝ≥0 m) (s t : ℝ≥0) (a υ : ℝ) :
    Submodule ℝ (Ambient P s t a) where
  carrier := image P F s t a υ
  zero_mem' := by
    refine ⟨fun _ _ _ => 0,?_,fun q => ?_⟩
    · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
      exact measurable_const
    change Represents ((scale υ s q.val)⁻¹ • (0 : State P a)) _
    rw [smul_zero]
    filter_upwards [Lp.coeFn_zero (Space a) 2 P] with ω hw
    rw [hw,Pi.zero_apply]
    exact Lp.coeFn_zero ℝ 2 (spatialMeasure a)
  add_mem' := by
    rintro u v ⟨H,hH,hu⟩ ⟨G,hG,hv⟩
    refine ⟨fun q ω x => H q ω x + G q ω x,?_,fun q => ?_⟩
    · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
      exact hH.add hG
    change Represents ((scale υ s q.val)⁻¹ • (u q + v q)) _
    rw [smul_add]
    exact (hu q).add (hv q)
  smul_mem' := by
    rintro c u ⟨H,hH,hu⟩
    refine ⟨fun q ω x => c * H q ω x,?_,fun q => ?_⟩
    · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
      exact measurable_const.mul hH
    change Represents ((scale υ s q.val)⁻¹ • c • u q) _
    rw [smul_comm]
    filter_upwards [hu q,Lp.coeFn_smul c (read υ u q)] with ω hw he
    change (⇑((c • read υ u q : State P a) ω)) =ᵐ[spatialMeasure a] _
    rw [he,Pi.smul_apply]
    filter_upwards [hw,Lp.coeFn_smul c (read υ u q ω)] with x hx h
    rw [h,Pi.smul_apply,hx]
    rfl

/-- Full shifted space of Lemma 2.20. The product norm is the maximum
of the F_s-coordinate norm and the discounted open-left supremum. -/
abbrev FullSpace (P : Measure Ω) (F : Filtration ℝ≥0 m) (s t : ℝ≥0) (a υ : ℝ) :=
  (lpMeas (Space a) ℝ (F s) 2 P) × (tailSpace P F s t a υ)

theorem complete_full (P : Measure Ω) (F : Filtration ℝ≥0 m) (s t : ℝ≥0) (a υ : ℝ) :
    CompleteSpace (FullSpace P F s t a υ) := by
  let : Fact (F s ≤ m) := ⟨F.le s⟩
  let : CompleteSpace (tailSpace P F s t a υ) := (closed_image P F s t a υ).completeSpace_coe
  unfold FullSpace
  infer_instance

theorem full_coordinate (U : FullSpace P F s t a υ) :
    ‖U‖ = max ‖U.1.val‖ (⨆ q : Ioc s t, ‖U.2.val q‖) := by
  rw [← lp.norm_eq_ciSup]
  rfl

/-- Every admissible trial gives a point in this Banach space. -/
theorem encode (hυ : 0 ≤ υ) (Y : Trial P F s t a) :
    ∃ U : FullSpace P F s t a υ, U.1.val = Y.state s ∧
      ∀ q : Ioc s t, U.2.val q = scale υ s q.val • Y.state q.val := by
  obtain ⟨C,hC⟩ := Y.bounded
  have hb : ∃ M : ℝ, ∀ q : Ioc s t, scale υ s q.val * ‖Y.state q.val‖ ≤ M := by
    refine ⟨Real.sqrt C,fun q => ?_⟩
    exact (mul_le_of_le_one_left (norm_nonneg _) (scale_le hυ q.property.1.le)).trans
      (Real.le_sqrt_of_sq_le (hC _ (Ioc_subset_Icc_self q.property)))
  obtain ⟨V,hV⟩ := realize Y.pred (fun q : Ioc s t => Y.state q.val)
    (fun q => Y.repr _ q.property) hb
  exact ⟨(⟨_,mem_lpMeas_iff_aestronglyMeasurable.mpr Y.past⟩,V),rfl,hV⟩

/-- Conversely, the two coordinates recover an admissible representative,
with its own prescribed initial random variable. -/
theorem decode (hυ : 0 ≤ υ) (U : FullSpace P F s t a υ) :
    ∃ Y : Trial P F s t a, U.1.val = Y.state s ∧
      ∀ q : Ioc s t, U.2.val q = scale υ s q.val • Y.state q.val := by
  let V : Block P F s t a υ := U.2
  let X (q : ℝ≥0) := if hq : q ∈ Ioc s t then read υ V.val ⟨q,hq⟩ else U.1.val
  have hx : X s = U.1.val := by simp [X]
  have hp : AEStronglyMeasurable[F s] (X s) P := by
    rw [hx]
    exact mem_lpMeas_iff_aestronglyMeasurable.mp U.1.property
  have he (q) (hq : q ∈ Ioc s t) : Represents (X q) (V.property.choose q) := by
    simp only [X,dite_eq_left hq]
    exact V.property.choose_spec.2 ⟨q,hq⟩
  have hb : ∃ C : ℝ, ∀ q ∈ Icc s t, ‖X q‖^2 ≤ C := by
    refine ⟨max (((scale υ s t)⁻¹ * ‖V.val‖)^2) (‖U.1.val‖^2),fun q _ => ?_⟩
    unfold X
    split
    · next h => exact le_max_of_le_left (pow_le_pow_left₀ (norm_nonneg _)
        (V.read_bound hυ ⟨q,h⟩) 2)
    · exact le_max_right _ _
  refine ⟨⟨_,V.property.choose_spec.1,X,hp,he,hb⟩,hx.symm,fun q => ?_⟩
  change V.val q = scale υ s q.val • X q.val
  simp only [X,dite_eq_left q.property,read,smul_inv_smul₀ (scale_pos _ _ _).ne']

def coordinates (hυ : 0 ≤ υ) (Y : Trial P F s t a) : FullSpace P F s t a υ :=
  (encode hυ Y).choose

theorem full_eq_iff (hst : s ≤ t) {Y Z : Trial P F s t a}
    {U V : FullSpace P F s t a υ}
    (hy : U.1.val = Y.state s ∧ ∀ q : Ioc s t, U.2.val q = scale υ s q.val • Y.state q.val)
    (hz : V.1.val = Z.state s ∧ ∀ q : Ioc s t, V.2.val q = scale υ s q.val • Z.state q.val) :
    U = V ↔ ∀ q ∈ Icc s t, Y.state q = Z.state q := by
  constructor
  · rintro rfl q hq
    rcases hq.1.eq_or_lt with e|e
    · subst q
      exact hy.1.symm.trans hz.1
    let p : Ioc s t := ⟨q,e,hq.2⟩
    exact smul_right_injective (State P a) (scale_pos υ s p.val).ne'
      ((hy.2 p).symm.trans (hz.2 p))
  intro h
  refine Prod.ext (Subtype.ext (hy.1.trans ((h s ⟨le_rfl,hst⟩).trans hz.1.symm))) ?_
  refine Subtype.ext (lp.ext (funext fun q => ?_))
  exact (hy.2 q).trans ((congrArg (fun x : State P a => scale υ s q.val • x)
    (h _ (Ioc_subset_Icc_self q.property))).trans (hz.2 q).symm)

theorem coordinates_eq_iff (hυ : 0 ≤ υ) (hst : s ≤ t) (Y Z : Trial P F s t a) :
    coordinates hυ Y = coordinates hυ Z ↔ ∀ q ∈ Icc s t, Y.state q = Z.state q :=
  full_eq_iff hst (encode hυ Y).choose_spec (encode hυ Z).choose_spec

theorem coordinates_surjective (hυ : 0 ≤ υ) (hst : s ≤ t) :
    Function.Surjective (coordinates (P := P) (F := F) (s := s) (t := t) (a := a) hυ) := by
  intro U
  obtain ⟨Y,hy⟩ := decode hυ U
  exact ⟨Y,(full_eq_iff hst (encode hυ Y).choose_spec hy).mpr (fun _ _ => rfl)⟩

theorem coordinates_norm_le_iff (hυ : 0 ≤ υ) (hst : s ≤ t) (Y : Trial P F s t a)
    {C : ℝ} (hC : 0 ≤ C) :
    ‖coordinates hυ Y‖ ≤ C ↔ ∀ q ∈ Icc s t, scale υ s q * ‖Y.state q‖ ≤ C := by
  have hy := (encode hυ Y).choose_spec
  let U := (encode hυ Y).choose
  have hh (q : Ioc s t) : ‖U.2.val q‖ = scale υ s q.val * ‖Y.state q.val‖ := by
    rw [show U.2.val q = _ from hy.2 q,norm_smul,Real.norm_eq_abs,abs_of_pos (scale_pos _ _ _)]
  have h0 : scale υ s s = 1 := by simp [scale,discount]
  change max ‖U.1.val‖ ‖U.2.val‖ ≤ C ↔ _
  rw [show U.1.val = _ from hy.1,max_le_iff]
  constructor
  · rintro ⟨hl,hr⟩ q hq
    rcases hq.1.eq_or_lt with e|e
    · subst q
      rwa [h0,one_mul]
    exact (hh ⟨q,e,hq.2⟩).symm.trans_le
      ((lp.norm_apply_le_norm ENNReal.top_ne_zero U.2.val _).trans hr)
  intro h
  refine ⟨by simpa only [h0,one_mul] using h s ⟨le_rfl,hst⟩,
    lp.norm_le_of_forall_le hC (fun q => (hh q).trans_le (h _ (Ioc_subset_Icc_self q.property)))⟩

end SheTheorem.Linear
