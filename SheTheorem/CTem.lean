module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

noncomputable section
open scoped BoundedContinuousFunction

namespace SheTheorem

/-- The positive exponents indexing the defining family of seminorms. -/
abbrev PositiveExponent := {μ : ℝ // 0 < μ}

/-- Exponential spatial weight in the definition of tempered paths. -/
def temWeight (μ : PositiveExponent) (x : ℝ) : ℝ := Real.exp (-μ.val * |x|)

/-- Continuous functions with finite weighted suprema at every positive exponent. -/
structure CTem where
  toContinuousMap : C(ℝ, ℝ)
  bounded : ∀ μ : PositiveExponent, ∃ M : ℝ, ∀ x, temWeight μ x * |toContinuousMap x| ≤ M

namespace CTem

instance : CoeFun CTem (fun _ => ℝ → ℝ) := ⟨fun f => f.toContinuousMap⟩

@[ext] theorem ext {f g : CTem} (h : ∀ x, f x = g x) : f = g := by
  cases f
  cases g
  congr 1
  exact ContinuousMap.ext h

/-- The weighted slice in the Banach space with the uniform norm. -/
def weighted (f : CTem) (μ : PositiveExponent) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => temWeight μ x * f x)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul f.toContinuousMap.continuous)
    (f.bounded μ).choose (fun x => by
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), temWeight]
        using (f.bounded μ).choose_spec x)

@[simp] theorem weighted_apply (f : CTem) (μ : PositiveExponent) (x : ℝ) :
    f.weighted μ x = temWeight μ x * f x := rfl

/-- The uniform norm of a weighted slice is the defining weighted supremum. -/
theorem weighted_norm (f : CTem) (μ : PositiveExponent) :
    ‖f.weighted μ‖ = ⨆ x, temWeight μ x * |f x| := by
  rw [BoundedContinuousFunction.norm_eq_iSup_norm]
  simp only [Real.norm_eq_abs, weighted_apply, abs_mul, temWeight, abs_of_pos (Real.exp_pos _)]

/-- Pull back the product of all weighted uniform topologies. -/
instance : TopologicalSpace CTem := TopologicalSpace.induced weighted inferInstance

theorem continuous_iff_weighted {A : Type*} [TopologicalSpace A] {u : A → CTem} :
    Continuous u ↔ ∀ μ, Continuous (fun a => (u a).weighted μ) :=
  continuous_induced_rng.trans continuous_pi_iff

/-- The distance in each coordinate is exactly the manuscript's seminorm of the difference. -/
theorem weighted_dist (f g : CTem) (μ : PositiveExponent) :
    dist (f.weighted μ) (g.weighted μ) = ⨆ x, temWeight μ x * |f x - g x| := by
  rw [BoundedContinuousFunction.dist_eq_iSup]
  simp only [Real.dist_eq, weighted_apply, ← mul_sub, abs_mul, temWeight, abs_of_pos (Real.exp_pos _)]

theorem weighted_injective : Function.Injective weighted := by
  intro f g h
  apply ext
  intro x
  let μ : PositiveExponent := ⟨1, zero_lt_one⟩
  have hx := congrArg (fun k : PositiveExponent → ℝ →ᵇ ℝ => k μ x) h
  exact mul_left_cancel₀ (Real.exp_ne_zero _) (show temWeight μ x * f x = temWeight μ x * g x from hx)

instance : T2Space CTem :=
  (show Topology.IsEmbedding weighted from ⟨⟨rfl⟩, weighted_injective⟩).t2Space

end CTem
end SheTheorem
