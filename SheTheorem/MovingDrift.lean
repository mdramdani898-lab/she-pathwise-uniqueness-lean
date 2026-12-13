module
public import SheTheorem.MovingPartition

@[expose] public section
open Topology Filter MeasureTheory Set Real
open scoped NNReal
noncomputable section
namespace SheTheorem.MovingTest
open TestMesh
variable {T : ℝ≥0} {Ω : Type*}

private theorem pair_limit {K : Set ℝ} (hk : IsCompact K)
    (g ψ : Option ℕ → ℝ → ℝ) (mg : ∀ i, Measurable (g i)) (mp : ∀ i, Measurable (ψ i))
    (off : ∀ i x, x ∉ K → ψ i x = 0)
    {A B : ℝ} (bg : ∀ i x, x ∈ K → ‖g i x‖ ≤ A) (bp : ∀ i x, x ∈ K → ‖ψ i x‖ ≤ B)
    (lg : ∀ x, Tendsto (fun i => g (some i) x) atTop (𝓝 (g none x)))
    (lp : ∀ x, Tendsto (fun i => ψ (some i) x) atTop (𝓝 (ψ none x))) :
    (∀ i, ‖spacePair (g i) (ψ i)‖ ≤ A * B * volume.real K) ∧
    Tendsto (fun i => spacePair (g (some i)) (ψ (some i))) atTop (𝓝 (spacePair (g none) (ψ none))) := by
  have he (i) : spacePair (g i) (ψ i) = ∫ x in K, g i x * ψ i x := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)).symm
    simp [off i x hx]
  have hb (i) (x) (hx : x ∈ K) : ‖g i x * ψ i x‖ ≤ A * B := by
    rw [norm_mul]
    exact mul_le_mul (bg i x hx) (bp i x hx) (norm_nonneg _) ((norm_nonneg _).trans (bg i x hx))
  simp_rw [he]
  refine ⟨fun i => norm_setIntegral_le_of_norm_le_const hk.measure_lt_top (hb i),?_⟩
  exact tendsto_integral_of_dominated_convergence (fun _ => A*B)
    (fun i => ((mg _).mul (mp _)).aestronglyMeasurable) (integrableOn_const hk.measure_lt_top.ne)
    (fun i => (ae_restrict_mem hk.measurableSet).mono (fun x hx => hb _ x hx))
    (Eventually.of_forall (fun x => (lg x).mul (lp x)))

private theorem rates_bounded {u : SolutionField Ω} {τ : Ω → WithTop ℝ≥0}
    {b σ : Coefficient} (η : MovingTest T) (ω : Ω)
    (hu : Continuous (fun p : ℝ × ℝ => u p.1.toNNReal ω p.2))
    (hv : Continuous (fun p : ℝ × ℝ => heatContinuation τ u p.1.toNNReal ω p.2))
    (hb : Measurable b) (hH : ConditionH b σ) :
    ∃ D : ℝ, ∀ q ∈ Ioc 0 (T:ℝ), (∀ i, ‖η.rate τ b u i ω q‖ ≤ D) ∧
      Tendsto (fun k => η.rate τ b u (some k) ω q) atTop (𝓝 (η.rate τ b u none ω q)) := by
  obtain ⟨_,_,h⟩ := hH
  obtain ⟨C,_,_,_,_,hC⟩ := h T
  have hK := (isCompact_Icc (a := 0) (b := (T:ℝ))).prod η.compact
  obtain ⟨U,hU⟩ := hK.exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨V,hV⟩ := hK.exists_bound_of_continuousOn hv.continuousOn
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn η.cont.continuousOn
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn η.cont₂.continuousOn
  obtain ⟨E,hE⟩ := hK.exists_bound_of_continuousOn η.cont_t.continuousOn
  let D := (C:ℝ) * (1 + |U|)
  refine ⟨‖(1/2:ℝ)‖ * (V*B*volume.real η.K) + D*A*volume.real η.K +
    V*E*volume.real η.K,?_⟩
  intro q hq
  have hq' := Ioc_subset_Icc_self hq
  let v (r : ℝ) := heatContinuation τ u r.toNNReal ω
  let G := stopField τ (driftSlice b u) q.toNNReal ω
  let r (i : Option ℕ) := i.elim q (fun k => right T k q)
  have hrv (i) : r i ∈ Icc 0 (T:ℝ) := by
    cases i with
    | none => exact hq'
    | some k => exact ⟨hq'.1.trans (bounds k hq).2.2.1,(bounds k hq).2.2.2⟩
  have cv (z : ℝ) : Continuous (v z) := hv.comp (continuous_const.prodMk continuous_id)
  have mg : Measurable G := by
    unfold G stopField
    split
    · exact hb.comp (measurable_const.prodMk (measurable_id.prodMk
        (hu.comp (continuous_const.prodMk continuous_id)).measurable))
    exact measurable_const
  have bg (x : ℝ) (hx : x ∈ η.K) : ‖G x‖ ≤ D := by
    unfold G stopField
    split
    · exact (le_add_of_nonneg_right (abs_nonneg _)).trans
        ((hC.growth _ (Real.toNNReal_le_iff_le_coe.mpr hq.2) x (u q.toNNReal ω x)).trans
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl
            ((hU (q,x) ⟨hq',hx⟩).trans (le_abs_self _))) C.property))
    rw [norm_zero]; unfold D; positivity
  have hl := (tendsto_ends hq).1
  have hr := (tendsto_ends hq).2
  have hvq (x : ℝ) (hx : x ∈ η.K) : ‖v q x‖ ≤ V := hV (q,x) ⟨hq',hx⟩
  have h₁ := pair_limit η.compact (fun _ => v q)
    (fun i => (η.slice (sample T i q)).second)
    (fun _ => (cv _).measurable) (fun _ => (SmoothTest.second_continuous _).measurable)
    (fun _ x hx => (η.off _ x hx).2.1) (fun _ => hvq)
    (fun i x hx => hB (sample T i q,x) ⟨sample_mem i hq,hx⟩)
    (fun _ => tendsto_const_nhds)
    (fun x => η.cont₂.continuousAt.tendsto.comp (hl.prodMk_nhds (tendsto_const_nhds (x := x))))
  have h₂ := pair_limit η.compact (fun _ => G)
    (fun i => (η.slice (sample T i q)).val)
    (fun _ => mg) (fun _ => (η.slice _).smooth.continuous.measurable)
    (fun _ x hx => (η.off _ x hx).1) (fun _ => bg)
    (fun i x hx => hA (sample T i q,x) ⟨sample_mem i hq,hx⟩)
    (fun _ => tendsto_const_nhds)
    (fun x => η.cont.continuousAt.tendsto.comp (hl.prodMk_nhds (tendsto_const_nhds (x := x))))
  have h₃ := pair_limit η.compact (fun i => v (r i)) (fun _ => η.dt q)
    (fun _ => (cv _).measurable)
    (fun _ => (η.cont_t.comp (continuous_const.prodMk continuous_id)).measurable)
    (fun _ x hx => (η.off _ x hx).2.2)
    (fun i x hx => hV (r i,x) ⟨hrv i,hx⟩)
    (fun _ x hx => hE (q,x) ⟨hq',hx⟩)
    (fun x => hv.continuousAt.tendsto.comp (hr.prodMk_nhds (tendsto_const_nhds (x := x))))
    (fun _ => tendsto_const_nhds)
  refine ⟨fun i => ?_, ((h₁.2.const_mul (1/2:ℝ)).add h₂.2).add h₃.2⟩
  unfold rate continuedWeakDrift
  refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add ?_ (h₂.1 i))) (h₃.1 i))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h₁.1 i) (norm_nonneg _)

/-- Pathwise convergence of all three deterministic terms. The drift is
always evaluated at the true integration time, so no continuity of b is used. -/
theorem rate_limit {u : SolutionField Ω} {τ : Ω → WithTop ℝ≥0}
    {b σ : Coefficient} (η : MovingTest T) (ω : Ω)
    (hu : Continuous (fun p : ℝ × ℝ => u p.1.toNNReal ω p.2))
    (hv : Continuous (fun p : ℝ × ℝ => heatContinuation τ u p.1.toNNReal ω p.2))
    (hb : Measurable b) (hH : ConditionH b σ)
    (hi : ∀ k, IntegrableOn (η.rate τ b u (some k) ω) (Ioc (0:ℝ) T)) :
    IntegrableOn (η.rate τ b u none ω) (Ioc (0:ℝ) T) ∧
    Tendsto (fun k => ∫ q in Ioc (0:ℝ) T, η.rate τ b u (some k) ω q) atTop
      (𝓝 (∫ q in Ioc (0:ℝ) T, η.rate τ b u none ω q)) := by
  obtain ⟨D,hD⟩ := η.rates_bounded ω hu hv hb hH
  have hm (k) := (hi k).aestronglyMeasurable
  have hl := (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := (T:ℝ)))).mono
    (fun q hq => (hD q hq).2)
  have hI : IntegrableOn (fun _ : ℝ => D) (Ioc (0:ℝ) T) := integrableOn_const measure_Ioc_lt_top.ne
  have bd (i) := (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := (T:ℝ)))).mono
    (fun q hq => (hD q hq).1 i)
  exact ⟨hI.integrable.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hl) (bd none),
    tendsto_integral_of_dominated_convergence _ hm hI (fun k => bd (some k)) hl⟩

end SheTheorem.MovingTest
