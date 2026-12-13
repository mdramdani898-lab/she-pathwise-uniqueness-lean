module
public import SheTheorem.WeakExistence.FieldMild

@[expose] public section
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard
open Strip
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {T R : ℝ≥0} {α : PositiveExponent}
    {W : WhiteNoise P F} {f : CTem} {U : space P F 2 T 0 α.val}
    {H G : SolutionField Ω} {b σ : Coefficient} {γ : ℝ} {φ : StateMollifier}

def centered (f : CTem) (H : SolutionField Ω) (q : Site T) (ω : Ω) :=
  H q.1 ω q.2 - initial f q.1 q.2

def Controls (P : Measure Ω) (T : ℝ≥0) (f : CTem) (H : SolutionField Ω) (μ M A : ℝ) :=
  TenBound P T 0 μ M H ∧ Increments P (centered (T:=T) f H) A μ

omit [IsProbabilityMeasure P] in
theorem Controls.transfer {μ M A : ℝ} (h : Controls P T f H μ M A) (hr : R ≤ T)
    (he : ∀ p : Site R, (fun ω => H p.1 ω p.2) =ᵐ[P] fun ω => G p.1 ω p.2) :
    Controls P R f G μ M A := by
  let e (q : Site R) : Site T := (⟨q.1.val,q.1.property.trans hr⟩,q.2)
  constructor
  · intro q
    obtain ⟨ha,hb⟩ := h.1 (e q)
    refine ⟨ha.ae_eq (he q),?_⟩
    rw [← Moments.norm_congr (he q)]
    exact hb
  · intro j p q hp hq
    obtain ⟨ha,hb⟩ := h.2 j (e p) (e q) hp hq
    have hd : (fun ω => centered f H (e q) ω - centered f H (e p) ω) =ᵐ[P]
        fun ω => centered f G q ω - centered f G p ω := by
      filter_upwards [he q,he p] with ω hq' hp'
      simp only [centered,e,hq',hp']
    refine ⟨ha.ae_eq hd,?_⟩
    rw [← Moments.norm_congr hd]
    exact hb

theorem FieldMild.restrict (h : FieldMild b σ W f T H) (hr : R ≤ T) :
    FieldMild b σ W f R H := by
  obtain ⟨hp,he⟩ := h
  exact ⟨hp,fun q => he (⟨q.1.val,q.1.property.trans hr⟩,q.2)⟩

/-- Uniform bounds in n for every weight, for one and the same family. -/
structure FamilyAt (b σ : Coefficient) (φ : StateMollifier) (W : WhiteNoise P F)
    (f : CTem) (T : ℝ≥0) (V : ℕ → SolutionField Ω) : Prop where
  continuous : ∀ n, 0 < n → ∀ ω, Continuous (fun p : ℝ≥0 × ℝ => V n p.1 ω p.2)
  predictable : ∀ n, 0 < n → PredictableField F (V n)
  start : ∀ n, 0 < n → ∀ ω x, V n 0 ω x = f x
  equation : ∀ n, 0 < n → FieldMild b (regularizeState φ σ n) W f T (V n)
  bounds : ∀ β : PositiveExponent, ∃ M A : ℝ, ∀ n, 0 < n → Controls P T f (V n) β.val M A

variable [F.IsRightContinuous] [F.IsComplete P]

theorem continuous_family (W : WhiteNoise P F) (h : ConditionHAt b σ γ)
    (hb : Measurable b) (hs : Measurable σ) (φ : StateMollifier) (f : CTem) (T : ℝ≥0) :
    ∃ V, FamilyAt b σ φ W f T V := by
  let a : PositiveExponent := ⟨1,zero_lt_one⟩
  obtain ⟨C,L,K,u,d,hh⟩ := h.2 T
  obtain ⟨V,hV,hu⟩ := regularized_ten_and_increments W a hh hb hs φ f
  obtain ⟨M,hM⟩ := hu a
  have hp (n : ℕ) (hn : 0 < n) := predictable_realization (U:=V n) (f:=f)
    (hM n hn).2 a.property.le (hV n hn).2.2
  have he (n : ℕ) (hn : 0 < n) := realization_rep (U:=V n) (f:=f)
    (hM n hn).2 a.property.le (hV n hn).2.2
  refine ⟨fun n => realization f (V n),fun n _ => continuous_realization f (V n),hp,
    fun n _ => realization_initial f (V n),fun n hn => ?_,fun β => ?_⟩
  · exact (mild_iff_field.mp (hV n hn).1).transfer hb (measurable_regularizeState φ hs n)
      (predictable_rep _) (hp n hn) (fun q => (he n hn q).symm)
  · obtain ⟨M',hm⟩ := hu β
    refine ⟨M',incrementCost β.val T * (C*(2+M')),fun n hn => ?_⟩
    exact Controls.transfer (H:=rep (V n)) (hm n hn) le_rfl (fun q => (he n hn q).symm)

omit [F.IsRightContinuous] [F.IsComplete P] in
private theorem class_of_field (B S : Source T) (a : PositiveExponent)
    (hh : PredictableField F H) (hm : FieldMild B.f S.f W f T H)
    {M : ℝ} (ht : TenBound P T 0 a.val M H) :
    ∃ U : space P F 2 T 0 a.val, Mild B S W a f U ∧
      ∀ q : Site T, (fun ω => rep U q.1 ω q.2) =ᵐ[P] fun ω => H q.1 ω q.2 := by
  have hle : (2:ℝ≥0∞) ≤ 10 := by norm_num
  have hl (q : Site T) := (ht q).1.mono_exponent hle
  have hd (q : Site T) : weight 0 a.val q * ‖(hl q).toLp _‖ ≤ M := by
    rw [Lp.norm_toLp]
    exact (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (ht q).1.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le hle)) (weight_pos _ _ _).le).trans (ht q).2
  obtain ⟨U,he⟩ := exists_class hh hl hd
  exact ⟨U,mild_iff_field.mpr (hm.transfer B.measurable S.measurable hh (predictable_rep U)
    fun q => (he q).symm),he⟩

variable {V V' : ℕ → SolutionField Ω}

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem FamilyAt.compatible (h : ConditionHAt b σ γ) (hb : Measurable b) (hs : Measurable σ)
    (hv : FamilyAt b σ φ W f R V) (hv' : FamilyAt b σ φ W f T V') (hr : R ≤ T)
    {n : ℕ} (hn : 0 < n) :
    ∀ᵐ ω ∂P, ∀ q : Site R, V n q.1 ω q.2 = V' n q.1 ω q.2 := by
  obtain ⟨C,L,K,u,d,hh⟩ := h.2 R
  let B := drift hh hb
  let S := diffusion hh hs φ hn
  let a : PositiveExponent := ⟨1,zero_lt_one⟩
  obtain ⟨M,A,h₁⟩ := hv.bounds a
  obtain ⟨N,D,h₂⟩ := hv'.bounds a
  obtain ⟨X,hX,hx⟩ := class_of_field B S a (hv.predictable n hn) (hv.equation n hn) (h₁ n hn).1
  obtain ⟨Y,hY,hy⟩ := class_of_field B S a (hv'.predictable n hn)
    ((hv'.equation n hn).restrict hr)
    ((h₂ n hn).transfer (G := V' n) hr fun _ => EventuallyEq.rfl).1
  have e := (existsUnique_mild_horizon B S W a f).unique hX hY
  have he (q : Site R) : ∀ᵐ ω ∂P, V n q.1 ω q.2 = V' n q.1 ω q.2 :=
    (hx q).symm.trans (((eq_iff_rep_ae X Y).mp e q).trans (hy q))
  let : Nonempty (Site R) := ⟨(⟨R,le_rfl⟩,0)⟩
  filter_upwards [ae_all_iff.mpr fun i => he (denseSeq (Site R) i)] with ω he'
  have hc : Continuous (fun q : Site R => (q.1.val,q.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  exact congrFun ((denseRange_denseSeq (Site R)).equalizer ((hv.continuous n hn ω).comp hc)
    ((hv'.continuous n hn ω).comp hc) (funext he'))

end SheTheorem.Picard
