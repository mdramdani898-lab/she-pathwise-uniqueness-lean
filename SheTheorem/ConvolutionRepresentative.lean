module

public import SheTheorem.WeightedConvolution
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.WeightedConvolution
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}

/-- Select jointly measurable versions using the separable space of deterministic
kernels. There is no separability assumption on the underlying sample space. -/
theorem version_of_kernel {D : Type*} [MeasurableSpace D]
    (ν : Measure (ℝ × ℝ)) [SFinite ν] (K : D → ℝ × ℝ → ℝ)
    (hm : Measurable (Function.uncurry K)) (hk : ∀ p, MemLp (K p) 2 ν)
    (Y : D → Lp ℝ 2 P)
    (he : ∀ p q, dist (Y p) (Y q) = dist ((hk p).toLp _) ((hk q).toLp _)) :
    ∃ X : D → Ω → ℝ, Measurable (Function.uncurry X) ∧
      ∀ p, X p =ᵐ[P] (Y p : Ω → ℝ) := by
  classical
  cases isEmpty_or_nonempty D with
  | inl h => exact ⟨fun _ _ => 0,measurable_const,fun p => isEmptyElim p⟩
  | inr h =>
    let : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
    let V (p : D) := (hk p).toLp _
    let d := TopologicalSpace.denseSeq (range V)
    let p₀ (i : ℕ) := (d i).property.choose
    let Z (i : ℕ) := Y (p₀ i)
    have hd (i : ℕ) : Measurable (fun p => dist (Z i) (Y p)) := by
      have hg : Measurable (fun z : D × ℝ × ℝ => (K (p₀ i) z.2 - K z.1 z.2)^2) :=
        ((hm.comp (measurable_const.prodMk measurable_snd)).sub hm).pow_const 2
      have heq : (fun p => dist (Z i) (Y p)) = (fun p =>
          Real.sqrt (∫ z, (K (p₀ i) z - K p z)^2 ∂ν)) := by
        funext p
        rw [he,dist_eq_norm]
        have hi : (∫ z, (K (p₀ i) z - K p z)^2 ∂ν) = ‖V (p₀ i) - V p‖^2 := by
          rw [← real_inner_self_eq_norm_sq,L2.inner_def]
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_sub (V (p₀ i)) (V p),
            (hk (p₀ i)).coeFn_toLp,(hk p).coeFn_toLp] with z hz h₁ h₂
          rw [hz,Pi.sub_apply]
          simp [V,h₁,h₂,sq]
        rw [hi,Real.sqrt_sq (norm_nonneg _)]
      rw [heq]
      exact Real.continuous_sqrt.measurable.comp
        (hg.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
    have cover (n : ℕ) (p : D) : ∃ i, dist (Z i) (Y p) < (1/2:ℝ)^n := by
      obtain ⟨i,hi⟩ := (TopologicalSpace.denseRange_denseSeq (range V)).exists_dist_lt
        ⟨V p,p,rfl⟩ (show 0 < (1/2:ℝ)^n by positivity)
      refine ⟨i,?_⟩
      change dist (Y (p₀ i)) (Y p) < _
      rw [he,dist_comm]
      change dist (V p) (V (p₀ i)) < _
      rw [show V (p₀ i) = (d i).val from (d i).property.choose_spec]
      exact hi
    let idx (n : ℕ) (p : D) := Nat.find (cover n p)
    let X (p : D) (ω : Ω) := limsup (fun n => Z (idx n p) ω) atTop
    refine ⟨X,?_,fun p => ?_⟩
    · apply Measurable.limsup
      intro n
      have hi : Measurable (idx n) := measurable_find (cover n) fun i =>
        measurableSet_lt (hd i) measurable_const
      have hz : Measurable (fun z : Ω × ℕ => Z z.2 z.1) :=
        measurable_from_prod_countable_left fun i => (Lp.stronglyMeasurable (Z i)).measurable
      exact hz.comp (measurable_snd.prodMk (hi.comp measurable_fst))
    · let e (n : ℕ) := Z (idx n p) - Y p
      have hs : Summable (fun n => ‖e n‖) := by
        apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ summable_geometric_two
        intro n
        rw [show e n = Z (idx n p) - Y p from rfl,← dist_eq_norm]
        exact (Nat.find_spec (cover n p)).le
      have ha := Lp.hasSum_coeFn_tsum (f := e) (tsum_eNorm_ne_top_iff_summable_norm.mpr hs)
      filter_upwards [ha,ae_all_iff.mpr (fun i => Lp.coeFn_sub (Z i) (Y p))] with ω hω hsub
      have ht : Tendsto (fun n => Z (idx n p) ω) atTop (𝓝 (Y p ω)) := by
        simpa only [e,hsub,Pi.sub_apply,sub_add_cancel,zero_add] using
          hω.summable.tendsto_atTop_zero.add_const (Y p ω)
      exact ht.limsup_eq

private theorem dist_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    dist (hf.toLp _) (hg.toLp _) ^ 2 = ∫ z, (f z - g z)^2 ∂μ := by
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hf.toLp _) (hg.toLp _),hf.coeFn_toLp,hg.coeFn_toLp]
    with z he hz hw
  rw [he,Pi.sub_apply,hz,hw]
  simp [sq]

/-- Weight the input measure by the square of the coefficient, then project
onto the deterministic plane. The projected measure need only be s-finite. -/
theorem version_of_multiplier {D α : Type*} [MeasurableSpace D] [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {π : α → ℝ × ℝ} (hp : Measurable π)
    {G : α → ℝ} (hg : Measurable G) (K : D → ℝ × ℝ → ℝ)
    (hm : Measurable (Function.uncurry K))
    (hf : ∀ p, MemLp (fun z => K p (π z) * G z) 2 μ)
    (Y : D → Lp ℝ 2 P)
    (he : ∀ p q, dist (Y p) (Y q) = dist ((hf p).toLp _) ((hf q).toLp _)) :
    ∃ X : D → Ω → ℝ, Measurable (Function.uncurry X) ∧
      ∀ p, X p =ᵐ[P] (Y p : Ω → ℝ) := by
  let w (z : α) := ENNReal.ofReal (G z ^ 2)
  have hw : Measurable w := (hg.pow_const 2).ennreal_ofReal
  let ν := (μ.withDensity w).map π
  have hk (p : D) : Measurable (K p) := hm.comp (measurable_const.prodMk measurable_id)
  have hi (p : D) : MemLp (K p) 2 ν := by
    rw [memLp_two_iff_integrable_sq (hk p).aestronglyMeasurable,
      ← lintegral_ofReal_ne_top_iff_integrable ((hk p).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun _ => sq_nonneg _)]
    unfold ν
    rw [lintegral_map ((hk p).pow_const 2).ennreal_ofReal hp,
      lintegral_withDensity_eq_lintegral_mul μ hw (g := fun z => ENNReal.ofReal (K p (π z)^2)) (((hk p).comp hp).pow_const 2).ennreal_ofReal]
    have heq : (w * (fun z => ENNReal.ofReal (K p (π z)^2))) =
        fun z => ENNReal.ofReal ((K p (π z)*G z)^2) := by
      funext z
      rw [Pi.mul_apply,mul_pow,ENNReal.ofReal_mul (sq_nonneg _),mul_comm]
    rw [heq]
    exact (lintegral_ofReal_ne_top_iff_integrable ((hf p).aestronglyMeasurable.pow 2)
      (Eventually.of_forall fun _ => sq_nonneg _)).mpr
      ((memLp_two_iff_integrable_sq (hf p).aestronglyMeasurable).mp (hf p))
  apply version_of_kernel ν K hm hi Y
  intro p q
  rw [he]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_sq,dist_sq]
  unfold ν
  rw [integral_map (f := fun z => (K p z - K q z)^2) hp.aemeasurable (((hk p).sub (hk q)).pow_const 2).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [w,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  ring

end SheTheorem.WeightedConvolution
