module
public import SheTheorem.WeakExistence.ContinuousField

@[expose] public section
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Strip
open Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {α : PositiveExponent}
    {U : space P F 2 T 0 α.val} {f : CTem} {A μ : ℝ}

def raw (f : CTem) (U : space P F 2 T 0 α.val) (ω : Ω) : Plane → ℝ :=
  version (fun p => remainder f U (clamp T p) ω)

def valid (f : CTem) (U : space P F 2 T 0 α.val) (ω : Ω) :=
  Continuous (raw f U ω) ∧ ∀ x, raw f U ω (0,x) = 0

/-- The remainder is zero on the exceptional samples. Outside the chosen
horizon only continuity and predictability of the extension are asserted. -/
def realization (f : CTem) (U : space P F 2 T 0 α.val) : SolutionField Ω := by
  classical
  exact fun t ω x => initial f t x + if valid f U ω then raw f U ω (t,x) else 0

theorem continuous_realization (f : CTem) (U : space P F 2 T 0 α.val) (ω : Ω) :
    Continuous (fun p : ℝ≥0 × ℝ => realization f U p.1 ω p.2) := by
  by_cases h : valid f U ω
  · simp only [realization,ite_eq_left h]
    exact (continuous_initial f).add (h.1.comp
      ((NNReal.continuous_coe.comp continuous_fst).prodMk continuous_snd))
  · simpa only [realization,ite_eq_right h,add_zero] using continuous_initial f

@[simp] theorem realization_initial (f : CTem) (U : space P F 2 T 0 α.val) (ω : Ω) (x : ℝ) :
    realization f U 0 ω x = f x := by
  by_cases h : valid f U ω
  · simp [realization,h,h.2 x]
  · simp [realization,h]

variable [IsProbabilityMeasure P]

theorem ae_valid (h : Increments P (remainder f U) A μ) (hp : 0 ≤ μ)
    (hi : ∀ x, (fun ω => rep U 0 ω x) =ᵐ[P] fun _ => f x) :
    ∀ᵐ ω ∂P, valid f U ω := by
  have hc : ∀ᵐ ω ∂P, Continuous (raw f U ω) := (h.estimate hp).ae_continuous
  have hz (x : ℝ) : ∀ᵐ ω ∂P, raw f U ω (0,x) = 0 := by
    filter_upwards [(h.estimate hp).modification (0,x),hi x] with ω hw he
    change raw f U ω (0,x) = remainder f U (clamp T (0,x)) ω at hw
    simp only [hw,clamp,remainder,Real.toNNReal_zero,min_eq_left (show (0:ℝ≥0) ≤ T from bot_le),
      initial_zero,he,sub_self]
  filter_upwards [hc,ae_all_iff.mpr (fun i => hz (denseSeq ℝ i))] with ω hw he
  refine ⟨hw,fun x => ?_⟩
  exact congrFun ((denseRange_denseSeq ℝ).equalizer
    (hw.comp ((continuous_const (y := (0:ℝ))).prodMk continuous_id'))
    (continuous_const (y := (0:ℝ))) (funext he)) x

theorem realization_ae (h : Increments P (remainder f U) A μ) (hp : 0 ≤ μ)
    (hi : ∀ x, (fun ω => rep U 0 ω x) =ᵐ[P] fun _ => f x) (t : ℝ≥0) (x : ℝ) :
    (fun ω => realization f U t ω x) =ᵐ[P]
      fun ω => initial f t x + remainder f U (clamp T (t,x)) ω := by
  filter_upwards [ae_valid h hp hi,(h.estimate hp).modification (t,x)] with ω hv hw
  simp only [realization,ite_eq_left hv]
  exact congrArg (initial f t x + ·) hw

theorem realization_rep (h : Increments P (remainder f U) A μ) (hp : 0 ≤ μ)
    (hi : ∀ x, (fun ω => rep U 0 ω x) =ᵐ[P] fun _ => f x) (q : Site T) :
    (fun ω => realization f U q.1 ω q.2) =ᵐ[P] fun ω => rep U q.1 ω q.2 := by
  filter_upwards [realization_ae h hp hi q.1 q.2] with ω hw
  change realization f U q.1 ω q.2 = initial f q.1 q.2 + remainder f U (clamp T (place q)) ω at hw
  rw [hw,clamp_place,remainder]
  ring

theorem predictable_realization [F.IsComplete P] (h : Increments P (remainder f U) A μ)
    (hp : 0 ≤ μ) (hi : ∀ x, (fun ω => rep U 0 ω x) =ᵐ[P] fun _ => f x) :
    PredictableField F (realization f U) := by
  apply predictable_of_continuous (continuous_realization f U)
  intro t x
  let q := clamp T (t,x)
  have ht : q.1.val ≤ t := by simp [q,clamp]
  have hm : Measurable[F q.1.val] (fun ω => rep U q.1 ω q.2) := by
    have hs := (predictable_rep U).measurable_section q.1
    let : MeasurableSpace Ω := F q.1.val
    exact hs.comp
      (measurable_id.prodMk (measurable_const (a := q.2)))
  have hb : Measurable[F t] (fun ω => initial f t x + remainder f U q ω) := by
    let : MeasurableSpace Ω := F t
    exact measurable_const.add ((hm.mono (F.mono ht) le_rfl).sub measurable_const)
  intro S hS
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hb hS)
  filter_upwards [realization_ae h hp hi t x] with ω hw
  exact show realization f U t ω x ∈ S ↔ initial f t x + remainder f U q ω ∈ S from by rw [hw]

end SheTheorem.Strip
