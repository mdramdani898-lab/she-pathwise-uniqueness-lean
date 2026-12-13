module
public import SheTheorem.WeakExistence.StripMoment
public import SheTheorem.TemperedHeatFlow
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Strip
open Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}

private def earlier (n : ℕ) (i : ℤ) : ℝ≥0 := (pt n i - mesh n).toNNReal

private theorem earlier_past (n : ℕ) (t : ℝ≥0) :
    earlier n (idx n t) = 0 ∨ earlier n (idx n t) < t := by
  have hu := (pt_bounds n t).2
  have hp : 0 < mesh n := by unfold mesh; positivity
  rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ t from bot_le) with he|ht
  · left
    apply Real.toNNReal_eq_zero.mpr
    rw [← he] at hu
    simp at hu
    rw [← he]
    simpa using sub_nonpos.mpr (hu.trans hp.le)
  · right
    apply NNReal.coe_lt_coe.mp
    rw [earlier,Real.coe_toNNReal']
    apply max_lt
    · exact (sub_lt_self _ hp).trans_le hu
    · exact ht

private theorem earlier_tendsto (t : ℝ≥0) :
    Tendsto (fun n => earlier n (idx n t)) atTop (𝓝 t) := by
  have hm : Tendsto mesh atTop (𝓝 0) := by
    unfold mesh
    simpa [one_div] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num))
  have hl : Tendsto (fun n => (t:ℝ) - mesh n) atTop (𝓝 (t:ℝ)) := by
    simpa using (tendsto_const_nhds (x := (t:ℝ))).sub hm
  have hu := tendsto_of_tendsto_of_tendsto_of_le_of_le hl (tendsto_const_nhds (x := (t:ℝ)))
    (fun n => (pt_bounds n t).1) (fun n => (pt_bounds n t).2)
  simpa [earlier,Function.comp_def] using (continuous_real_toNNReal.tendsto _).comp (hu.sub hm)

/-- An adapted, pathwise jointly continuous real field is predictable in
(time, sample) jointly with the spatial Borel variable. -/
theorem predictable_of_continuous {V : SolutionField Ω}
    (hc : ∀ ω, Continuous (fun p : ℝ≥0 × ℝ => V p.1 ω p.2))
    (ha : ∀ t x, Measurable[F t] (fun ω => V t ω x)) : PredictableField F V := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let u (x : ℝ) (p : ℝ≥0 × Ω) := V p.1 p.2 x
  have hu (x : ℝ) : Measurable (u x) := by
    let past (n : ℕ) (p : (ℝ≥0 × Ω) × ℤ) :=
      if earlier n p.2 = 0 ∨ earlier n p.2 < p.1.1 then V (earlier n p.2) p.1.2 x else 0
    have hp (n : ℕ) : Measurable (past n) :=
      measurable_from_prod_countable_left fun i => predictable_past (ha (earlier n i) x)
    let sample (n : ℕ) (p : ℝ≥0 × Ω) := past n (p,idx n p.1)
    have hs (n : ℕ) : Measurable (sample n) :=
      (hp n).comp (measurable_id.prodMk (Int.measurable_floor.comp
        ((measurable_coe_nnreal_real.comp (predictable_time (F := F))).mul_const _)))
    have he : (fun p => limsup (fun n => sample n p) atTop) = u x := by
      funext p
      have ht : Tendsto (fun n => sample n p) atTop (𝓝 (u x p)) := by
        simp only [sample,past,earlier_past,ite_true]
        exact ((hc p.2).tendsto (p.1,x)).comp ((earlier_tendsto p.1).prodMk_nhds
          (tendsto_const_nhds (x := x)))
      exact ht.limsup_eq
    rw [← he]
    exact Measurable.limsup hs
  have hm := measurable_uncurry_of_continuous_of_measurable (u := u)
    (fun p => (hc p.2).comp (continuous_const.prodMk continuous_id')) hu
  exact hm.comp measurable_swap

theorem continuous_initial (f : CTem) : Continuous (fun p : ℝ≥0 × ℝ => initial f p.1 p.2) := by
  have he (t : ℝ≥0) (x : ℝ) : initial f t x = CTem.heat t f x := by
    by_cases ht : t = 0
    · simp [ht]
    rw [initial,ite_eq_right ht,CTem.heat_apply,heatAverage_eq_sub _ (by exact_mod_cast
      (show 0 < t from pos_of_ne_zero ht))]
  simp_rw [he]
  exact CTem.continuous_joint_eval.comp (((CTem.continuous_heat_path f).comp
    continuous_fst).prodMk continuous_snd)

end SheTheorem.Strip
