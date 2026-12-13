module
public import SheTheorem.WeakExistence.WeightedStrip

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Strip
open Picard

/-- Continuity in every exponential seminorm before constructing the slices. -/
def Regular (u : ℝ≥0 → ℝ → ℝ) :=
  ∀ (a : PositiveExponent) (t : ℝ≥0) (ε : ℝ), 0 < ε →
    ∀ᶠ s in 𝓝 t, ∀ x, temWeight a x * |u s x - u t x| ≤ ε

theorem Regular.add {u v : ℝ≥0 → ℝ → ℝ} (hu : Regular u) (hv : Regular v) :
    Regular (fun t x => u t x + v t x) := by
  intro a t ε he
  filter_upwards [hu a t _ (half_pos he),hv a t _ (half_pos he)] with s h₁ h₂ x
  rw [add_sub_add_comm]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (show 0 ≤ temWeight a x from
    (exp_pos _).le)).trans ?_
  rw [mul_add]
  linarith [h₁ x,h₂ x]

theorem regular_heat (f : CTem) : Regular (initial f) := by
  have he (t : ℝ≥0) (x : ℝ) : initial f t x = CTem.heat t f x := by
    by_cases ht : t = 0
    · simp [ht]
    rw [initial,ite_eq_right ht,CTem.heat_apply,heatAverage_eq_sub _ (by exact_mod_cast
      (show 0 < t from pos_of_ne_zero ht))]
  intro a t ε hε
  have hc := CTem.continuous_iff_weighted.mp (CTem.continuous_heat_path f) a
  filter_upwards [Metric.tendsto_nhds.mp (hc.tendsto t) ε hε] with s hs x
  rw [he,he]
  have hx := BoundedContinuousFunction.dist_coe_le_dist
    (f:=CTem.weighted (CTem.heat s f) a) (g:=CTem.weighted (CTem.heat t f) a) x
  simpa only [Real.dist_eq,CTem.weighted_apply,← mul_sub,abs_mul,
    abs_of_pos (show 0 < temWeight a x from exp_pos _)] using hx.trans hs.le

private theorem transfer_bound {u v : ℝ → ℝ} {a : PositiveExponent}
    (h : ∃ M : ℝ, ∀ x, temWeight a x * |u x| ≤ M)
    (he : ∀ x, temWeight a x * |v x - u x| ≤ 1) :
    ∃ M : ℝ, ∀ x, temWeight a x * |v x| ≤ M := by
  obtain ⟨M,hm⟩ := h
  refine ⟨1+M,fun x => ?_⟩
  have hl : |v x| ≤ |v x - u x| + |u x| := by simpa using abs_sub_le (v x) (u x) 0
  exact (mul_le_mul_of_nonneg_left hl (show 0 ≤ temWeight a x from (exp_pos _).le)).trans
    (by rw [mul_add]; exact add_le_add (he x) (hm x))

/-- Finiteness propagates from time zero on the connected time axis. -/
theorem Regular.path {u : ℝ≥0 → ℝ → ℝ} (hu : Regular u) (f : CTem)
    (hi : ∀ x, u 0 x = f x) (hc : ∀ t, Continuous (u t)) :
    ∃ v : C(ℝ≥0, CTem), ∀ t x, v t x = u t x := by
  have hb (a : PositiveExponent) (t : ℝ≥0) : ∃ M : ℝ, ∀ x, temWeight a x * |u t x| ≤ M := by
    let S := {s | ∃ M : ℝ, ∀ x, temWeight a x * |u s x| ≤ M}
    have ho : IsOpen S := by
      apply isOpen_iff_mem_nhds.mpr
      intro r hr
      filter_upwards [hu a r 1 one_pos] with s hs
      exact transfer_bound hr hs
    have hp : IsOpen Sᶜ := by
      apply isOpen_iff_mem_nhds.mpr
      intro r hr
      filter_upwards [hu a r 1 one_pos] with s hs
      intro hm
      exact hr (transfer_bound hm fun x => by rw [abs_sub_comm]; exact hs x)
    have hz : (0:ℝ≥0) ∈ S := by
      change ∃ M : ℝ, ∀ x, temWeight a x * |u 0 x| ≤ M
      simp_rw [hi]
      exact f.bounded a
    have he := IsClopen.eq_univ (show IsClopen S from ⟨isOpen_compl_iff.mp hp,ho⟩) ⟨0,hz⟩
    exact show t ∈ S from he.symm ▸ mem_univ t
  let v (t : ℝ≥0) : CTem := ⟨⟨u t,hc t⟩,fun a => hb a t⟩
  refine ⟨⟨v,CTem.continuous_iff_weighted.mpr ?_⟩,fun _ _ => rfl⟩
  intro a
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hu a t _ (half_pos hε)] with s hs
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
  intro x
  rw [Real.dist_eq,CTem.weighted_apply,CTem.weighted_apply,← mul_sub,abs_mul,
    abs_of_pos (show 0 < temWeight a x from exp_pos _)]
  exact hs x

end SheTheorem.Strip
