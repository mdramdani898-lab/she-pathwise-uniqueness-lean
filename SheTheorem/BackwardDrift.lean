module
public import SheTheorem.BackwardNoise

@[expose] public section
open Topology Filter MeasureTheory Set Real
open scoped NNReal
noncomputable section
namespace SheTheorem.Backward
variable {Ω : Type*} {T : ℝ≥0} {u : SolutionField Ω} {τ : Ω → WithTop ℝ≥0}
    {b : Coefficient}

private def cost (A B : ℝ) := ∫ x : ℝ, A*B * exp (-1*|x|)

private theorem pair_limit {g : ℝ → ℝ} {ψ : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {A B κ : ℝ}
    (hg : Measurable g) (bg : ∀ x, ‖g x‖ ≤ A * exp (κ*|x|))
    (hp : ∀ n, Continuous (ψ n)) (bp : ∀ n x, ‖ψ n x‖ ≤ B * exp (-(κ+1)*|x|))
    (hl : ∀ x, Tendsto (fun n => ψ n x) atTop (𝓝 (f x))) :
    (∀ n, ‖spacePair g (ψ n)‖ ≤ cost A B) ∧
    Integrable (fun x => g x * f x) ∧
    Tendsto (fun n => spacePair g (ψ n)) atTop (𝓝 (spacePair g f)) := by
  have hI := (integrable_exp_neg_abs (show (0:ℝ) < 1 by norm_num)).const_mul (A*B)
  have hM (n) := (hg.mul (hp n).measurable).aestronglyMeasurable (μ := volume)
  have hd (n : ℕ) : ∀ᵐ x ∂(volume : Measure ℝ), ‖g x * ψ n x‖ ≤ A*B * exp (-1*|x|) :=
    Eventually.of_forall fun x => product_decay x (bg x) (bp n x)
  have hL : ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (fun n => g x * ψ n x) atTop (𝓝 (g x*f x)) :=
    Eventually.of_forall fun x => (hl x).const_mul _
  refine ⟨fun n => norm_integral_le_of_norm_le hI (hd n),?_,
    tendsto_integral_of_dominated_convergence _ hM hI hd hL⟩
  exact hI.mono' (aestronglyMeasurable_of_tendsto_ae atTop hM hL)
    (Eventually.of_forall fun x => le_of_tendsto (((hl x).const_mul (g x)).norm)
      (Eventually.of_forall fun n => product_decay x (bg x) (bp n x)))

theorem pair_cut {g : ℝ → ℝ} {A : ℝ} {κ : PositiveExponent} (φ : SmoothTest)
    (hg : Measurable g) (bg : ∀ x, ‖g x‖ ≤ A * exp (κ.val*|x|)) (t : ℝ≥0) :
    Integrable (fun x => g x * φ.flow t x) ∧
    Tendsto (fun n => spacePair g (fun x => cut n x * φ.flow t x)) atTop
      (𝓝 (spacePair g (φ.flow t))) := by
  obtain ⟨M,_,hM⟩ := φ.exponential_tail t (a := κ.val+1) (by have := κ.property; positivity)
  refine (pair_limit (ψ := fun n x => cut n x * φ.flow t x) (B := M) hg bg
    (fun n => (cut n).smooth.continuous.mul (φ.smooth_flow _).continuous) ?_ ?_).2
  · intro n x
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cut_norm n x)).trans
      (hM _ ⟨t.property,le_rfl⟩ x)
  intro x
  apply tendsto_const_nhds.congr'
  filter_upwards [cut_eventually x] with n hn
  rw [hn,one_mul]

theorem rate_split (φ : SmoothTest) (T : ℝ≥0) (ω : Ω) (q : ℝ)
    (hv : Continuous (heatContinuation τ u q.toNNReal ω)) (n : ℕ) :
    (tests φ T n).rate τ b u none ω q =
      spacePair (stopField τ (driftSlice b u) q.toNNReal ω)
        (fun x => cut n x * φ.flow (T-q) x) +
      spacePair (heatContinuation τ u q.toNNReal ω) (residual φ T n q) := by
  let η := tests φ T n
  let g := heatContinuation τ u q.toNNReal ω
  have hc : Continuous (η.dt q) := η.cont_t.comp (continuous_const.prodMk continuous_id)
  have hK : HasCompactSupport (η.dt q) := HasCompactSupport.of_support_subset_isCompact
    η.compact (fun x hx => by
      by_contra h
      exact hx (η.off q x h).2.2)
  have h₁ : Integrable (fun x => g x * η.dt q x) :=
    (hv.mul hc).integrable_of_hasCompactSupport (hK.mul_left (f := g))
  have h₂ : Integrable (fun x => g x * (η.slice q).second x) :=
    (hv.mul (η.slice q).second_continuous).integrable_of_hasCompactSupport
      ((η.slice q).compact.deriv.deriv.mul_left (f := g))
  have he : spacePair g (residual φ T n q) = spacePair g (η.dt q) +
      (1/2) * spacePair g (η.slice q).second := by
    unfold spacePair
    rw [← integral_const_mul,← integral_add h₁ (h₂.const_mul (1/2))]
    apply integral_congr_ae
    filter_upwards [] with x
    change g x * (η.dt q x + 1/2 * (η.slice q).second x) = _
    ring
  rw [MovingTest.rate_eq,he]
  change (1/2:ℝ) * spacePair g (η.slice q).second + spacePair _ (η.slice q).val +
    spacePair g (η.dt q) = spacePair _ (η.slice q).val + _
  abel

def drift (φ : SmoothTest) (T : ℝ≥0) (G : SolutionField Ω) (ω : Ω) (q : ℝ) :=
  spacePair (G q.toNNReal ω) (φ.flow (T-q))

/-- Two dominated limits: first space, then time. Only the spatial
tempered norm of this one continued path appears in the error estimate. -/
theorem drift_limit (φ : SmoothTest) (T : ℝ≥0) (ω : Ω) (κ : PositiveExponent)
    {A : ℝ} (hG : ∀ t ≤ T, ∀ x,
      ‖stopField τ (driftSlice b u) t ω x‖ ≤ A * exp (κ.val*|x|))
    (hm : ∀ t, Measurable (stopField τ (driftSlice b u) t ω))
    {v : ℝ≥0 → CTem} (hv : Continuous v) (he : ∀ t x, heatContinuation τ u t ω x = v t x)
    (hi : ∀ n, IntegrableOn ((tests φ T n).rate τ b u none ω) (Ioc (0:ℝ) T)) :
    IntegrableOn (drift φ T (stopField τ (driftSlice b u)) ω) (Ioc (0:ℝ) T) ∧
    Tendsto (fun n => ∫ q in Ioc (0:ℝ) T, (tests φ T n).rate τ b u none ω q) atTop
      (𝓝 (∫ q in Ioc (0:ℝ) T, drift φ T (stopField τ (driftSlice b u)) ω q)) := by
  obtain ⟨V,hV⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    (CTem.continuous_iff_weighted.mp hv κ).continuousOn
  have hk : 0 ≤ κ.val+1 := by have := κ.property; positivity
  obtain ⟨M,_,hM⟩ := φ.exponential_tail T hk
  obtain ⟨N,hN⟩ := residual_bound φ T hk
  let D := cost A M + cost V N
  let l := drift φ T (stopField τ (driftSlice b u)) ω
  let g (n : ℕ) := (tests φ T n).rate τ b u none ω
  have aux (q : ℝ) (hq : q ∈ Ioc 0 (T:ℝ)) :
      (∀ n, ‖g n q‖ ≤ D) ∧ Tendsto (fun n => g n q) atTop (𝓝 (l q)) := by
    have hqt := Real.toNNReal_le_iff_le_coe.mpr hq.2
    have hlag : (T:ℝ)-q ∈ Icc 0 (T:ℝ) := ⟨sub_nonneg.mpr hq.2,sub_le_self _ hq.1.le⟩
    have h₁ := pair_limit (ψ := fun n x => cut n x * φ.flow (T-q) x)
      (f := φ.flow (T-q)) (B := M) (hm _) (hG _ hqt)
      (fun n => (cut n).smooth.continuous.mul (φ.smooth_flow _).continuous)
      (fun n x => by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (cut_norm _ _)).trans (hM _ hlag _))
      (fun x => by
        apply tendsto_const_nhds.congr'
        filter_upwards [cut_eventually x] with n hn
        rw [hn,one_mul])
    have hc : Continuous (heatContinuation τ u q.toNNReal ω) := by
      simp_rw [show heatContinuation τ u q.toNNReal ω = (v q.toNNReal).toContinuousMap from
        funext (he _)]
      exact (v _).toContinuousMap.continuous
    have h₂ := pair_limit (ψ := fun n => residual φ T n q) (f := fun _ => 0)
      (A := V) (κ := κ.val) hc.measurable (fun x => by
        rw [he,Real.norm_eq_abs]
        exact ((v _).exponential_bound κ _).trans
          (mul_le_mul_of_nonneg_right (hV _ ⟨bot_le,hqt⟩) (exp_pos _).le))
      (fun n => (((tests φ T n).cont_t.comp (continuous_const.prodMk continuous_id))).add
        (continuous_const.mul (SmoothTest.second_continuous _)))
      (fun n => hN n q (Ioc_subset_Icc_self hq)) (residual_limit φ T q)
    have hs (n) := rate_split (b := b) φ T ω q hc n
    unfold g
    simp_rw [hs]
    refine ⟨fun n => (norm_add_le ..).trans (add_le_add (h₁.1 n) (h₂.1 n)),?_⟩
    have hz : spacePair (heatContinuation τ u q.toNNReal ω) (fun _ => 0) = 0 := by simp [spacePair]
    simpa only [hz,add_zero,l,drift] using h₁.2.2.add h₂.2.2
  have hL := (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono
    (fun q hq => (aux q hq).2)
  have hD (n) := (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono
    (fun q hq => (aux q hq).1 n)
  have hI : IntegrableOn (fun _ : ℝ => D) (Ioc (0:ℝ) T) := integrableOn_const measure_Ioc_lt_top.ne
  have hMe (n) := (hi n).aestronglyMeasurable
  exact ⟨hI.integrable.mono' (aestronglyMeasurable_of_tendsto_ae atTop hMe hL)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
      exact le_of_tendsto (aux q hq).2.norm (Eventually.of_forall (aux q hq).1)),
    tendsto_integral_of_dominated_convergence _ hMe hI hD hL⟩

end SheTheorem.Backward
