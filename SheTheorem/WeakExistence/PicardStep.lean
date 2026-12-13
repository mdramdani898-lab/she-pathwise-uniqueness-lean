module

public import SheTheorem.WeakExistence.PicardDrift

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard

/-- Upper bound on the squared Lipschitz factor, before taking the supremum over time. -/
def factor (μ Lb Lσ r : ℝ) : ℝ :=
  4 * (Real.exp (2*μ^2*r)*r^2*Lb^2 + Real.exp (μ^2*r)*(Real.sqrt r / Real.sqrt Real.pi)*Lσ^2)

theorem factor_small (μ Lb Lσ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 ≤ r → r ≤ δ → factor μ Lb Lσ r ≤ 1/4 := by
  have hc : Continuous (factor μ Lb Lσ) := by unfold factor; fun_prop
  have he := hc.continuousAt (x := 0) |>.eventually
    (gt_mem_nhds (show factor μ Lb Lσ 0 < 1/4 by norm_num [factor]))
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ/2, by positivity, fun r hr hd => (hb ?_).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hr]
  linarith

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {T r : ℝ≥0} {μ : ℝ}
    (B S : Source T) (W : WhiteNoise P F) (hμ : 0 ≤ μ)

/-- The two inhomogeneous terms at a deterministic site. The common heat
evolution of the initial datum cancels out of every difference. -/
def step (U : space P F 2 T 0 μ) (hr : r ≤ T) (x : ℝ) : Lp ℝ 2 P :=
  B.deterministic U hμ hr x + S.noise U W hμ hr x

theorem step_sq_le (U V : space P F 2 T 0 μ) (hr : r ≤ T) (x : ℝ) :
    (Real.exp (-μ*|x|) * ‖step B S W hμ U hr x - step B S W hμ V hr x‖)^2 ≤
      factor μ B.lip S.lip r * ‖U - V‖^2 := by
  have hn (u v : Lp ℝ 2 P) : ‖u + v‖ ^ 2 ≤ 2*(‖u‖^2 + ‖v‖^2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans ?_
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  unfold step
  rw [add_sub_add_comm, mul_pow]
  refine (mul_le_mul_of_nonneg_left (hn _ _) (sq_nonneg _)).trans ?_
  have hb := B.deterministic_sq_le U V hμ hr x
  have hs := S.noise_sq_le U V W hμ hr x
  unfold factor
  convert mul_le_mul_of_nonneg_left (add_le_add hb hs) (by norm_num : (0:ℝ) ≤ 2) using 1 <;> ring

theorem step_short (hT : ∀ t : ℝ, 0 ≤ t → t ≤ T → factor μ B.lip S.lip t ≤ 1/4)
    (U V : space P F 2 T 0 μ) (hr : r ≤ T) (x : ℝ) :
    Real.exp (-μ*|x|) * ‖step B S W hμ U hr x - step B S W hμ V hr x‖ ≤
      (1/2 : ℝ) * ‖U - V‖ := by
  have h := (step_sq_le B S W hμ U V hr x).trans
    (mul_le_mul_of_nonneg_right (hT r r.property hr) (sq_nonneg _))
  nlinarith [norm_nonneg (U - V)]

/-- On a sufficiently short horizon the full weighted supremum of the
differences contracts. This estimate is independent of the choice of any
jointly predictable version of the output. -/
theorem step_sup_short (hT : ∀ t : ℝ, 0 ≤ t → t ≤ T → factor μ B.lip S.lip t ≤ 1/4)
    (U V : space P F 2 T 0 μ) :
    (⨆ q : Site T, weight 0 μ q *
      ‖step B S W hμ U q.1.property q.2 - step B S W hμ V q.1.property q.2‖) ≤
      (1/2 : ℝ) * ‖U - V‖ := by
  apply ciSup_le
  intro q
  simpa [weight, neg_mul] using step_short B S W hμ hT U V q.1.property q.2

/-- A single positive time window works for all inputs on the original
horizon, uniformly in the observation site. -/
theorem exists_short_window :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U V : space P F 2 T 0 μ, ∀ r : ℝ≥0, ∀ hr : r ≤ T,
      (r : ℝ) ≤ δ → ∀ x : ℝ,
      Real.exp (-μ*|x|) * ‖step B S W hμ U hr x - step B S W hμ V hr x‖ ≤
        (1/2 : ℝ) * ‖U - V‖ := by
  obtain ⟨δ,hδ,h⟩ := factor_small μ B.lip S.lip
  refine ⟨δ,hδ, fun U V r hr hd x => ?_⟩
  have hh := (step_sq_le B S W hμ U V hr x).trans
    (mul_le_mul_of_nonneg_right (h r r.property hd) (sq_nonneg _))
  nlinarith [norm_nonneg (U - V)]

/-- Restrict the original estimates, keeping exactly the same Lipschitz constants. -/
def Source.restrict (A : Source T) {R : ℝ≥0} (hR : R ≤ T) : Source R :=
  ⟨A.f, A.measurable, A.C, A.lip, fun t ht => A.growth t (ht.trans hR),
    fun t ht => A.bound t (ht.trans hR)⟩

/-- The input norm here is taken on the short interval itself. This does
not require extending candidate inputs with uniform bounds up to T. -/
theorem short_horizons :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℝ≥0, ∀ hR : R ≤ T, (R : ℝ) ≤ δ →
      ∀ U V : space P F 2 R 0 μ,
      (⨆ q : Site R, weight 0 μ q *
        ‖step (B.restrict hR) (S.restrict hR) W hμ U q.1.property q.2 -
          step (B.restrict hR) (S.restrict hR) W hμ V q.1.property q.2‖) ≤
        (1/2 : ℝ) * ‖U - V‖ := by
  obtain ⟨δ,hδ,h⟩ := factor_small μ B.lip S.lip
  exact ⟨δ,hδ, fun _ hR hd => step_sup_short (B.restrict hR) (S.restrict hR) W hμ
    (fun t ht ht' => h t ht (ht'.trans hd))⟩

end SheTheorem.Picard
