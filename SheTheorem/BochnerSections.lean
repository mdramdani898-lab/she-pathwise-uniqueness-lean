module
public import SheTheorem.MildRestart

@[expose] public section
open MeasureTheory MeasurableSpace Set Filter Topology
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.HilbertIntegral
variable {α β : Type*} [ma : MeasurableSpace α] [mb : MeasurableSpace β]

private theorem small_section_set {s : Set (α × β)} (hs : MeasurableSet s) :
    ∃ C : Set (Set β), C.Countable ∧ generateFrom C ≤ mb ∧
      MeasurableSet[ma.prod (generateFrom C)] s := by
  induction s, hs using induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => exact ⟨∅,countable_empty,generateFrom_le (by simp),@MeasurableSet.empty _ (ma.prod (generateFrom ∅))⟩
  | basic s hs =>
    obtain ⟨u,hu,v,hv,rfl⟩ := hs
    exact ⟨{v}, countable_singleton _, generateFrom_le (by simpa using hv),
      MeasurableSet.prod hu (measurableSet_generateFrom (mem_singleton v))⟩
  | compl s _ ih =>
    obtain ⟨C,hc,hm,h⟩ := ih
    exact ⟨C,hc,hm,h.compl⟩
  | iUnion f _ _ ih =>
    choose C hc hm h using ih
    refine ⟨⋃ i, C i, countable_iUnion hc, generateFrom_le ?_, MeasurableSet.iUnion fun i =>
      prod_mono le_rfl (generateFrom_mono (subset_iUnion C i)) _ (h i)⟩
    intro s hs
    obtain ⟨i,hi⟩ := mem_iUnion.mp hs
    exact hm i _ (measurableSet_generateFrom hi)

private theorem small_sections {f : α × β → ℝ} (hf : Measurable f) :
    ∃ m : MeasurableSpace β, @CountablyGenerated β m ∧ m ≤ mb ∧ Measurable[ma.prod m] f := by
  choose C hc hm h using fun n => small_section_set (hf (measurableSet_natGeneratingSequence (α := ℝ) n))
  refine ⟨generateFrom (⋃ i, C i), @CountablyGenerated.mk β (generateFrom (⋃ i, C i)) ⟨_,countable_iUnion hc,rfl⟩, generateFrom_le ?_,?_⟩
  · intro s hs
    obtain ⟨i,hi⟩ := mem_iUnion.mp hs
    exact hm i _ (measurableSet_generateFrom hi)
  · rw [← generateFrom_natGeneratingSequence ℝ]
    apply @measurable_generateFrom _ _ (ma.prod (generateFrom (⋃ i, C i)))
    rintro _ ⟨i,rfl⟩
    exact prod_mono le_rfl (generateFrom_mono (subset_iUnion C i)) _ (h i)

variable {ν : Measure β} [IsFiniteMeasure ν] {E : Type*} [NormedAddCommGroup E]

/-- A jointly measurable scalar field gives strongly measurable L² sections,
even when the full sample sigma algebra is not countably generated. -/
theorem stronglyMeasurable_sections {f : α → β → ℝ}
    (hf : Measurable (Function.uncurry f)) (hi : ∀ q, MemLp (f q) 2 ν)
    (X : α → E) (hd : ∀ q r, dist (X q) (X r) ^ 2 = ∫ z, (f q z - f r z)^2 ∂ν) :
    StronglyMeasurable X := by
  classical
  cases isEmpty_or_nonempty α with
  | inl => rw [show X = fun _ => 0 from funext fun q => isEmptyElim q]; exact stronglyMeasurable_const
  | inr h =>
    obtain ⟨m,hm,hle,hf'⟩ := small_sections hf
    let : MeasurableSpace β := mb
    let : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
    have hmem (q : α) : (hi q).toLp _ ∈ lpMeas ℝ ℝ m 2 ν := by
      have hq : Measurable[m] (f q) := hf'.comp (measurable_const.prodMk measurable_id)
      exact mem_lpMeas_iff_aestronglyMeasurable.mpr
        (hq.stronglyMeasurable.aestronglyMeasurable.congr (hi q).coeFn_toLp.symm)
    let V (q : α) := lpMeasToLpTrimLie ℝ ℝ 2 ν hle ⟨_,hmem q⟩
    have he (q r : α) : dist (X q) (X r) = dist (V q) (V r) := by
      unfold V
      rw [LinearIsometryEquiv.dist_map]
      change _ = dist ((hi q).toLp _) ((hi r).toLp _)
      apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      rw [hd,dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub ((hi q).toLp _) ((hi r).toLp _),
        (hi q).coeFn_toLp,(hi r).coeFn_toLp] with z hz hq hr
      rw [hz,Pi.sub_apply,hq,hr]; simp [sq]
    let d := TopologicalSpace.denseSeq (range V)
    let p (i : ℕ) := (d i).property.choose
    have cover (n : ℕ) (q : α) : ∃ i, dist (X q) (X (p i)) < (1/2:ℝ)^n := by
      obtain ⟨i,hi⟩ := (TopologicalSpace.denseRange_denseSeq (range V)).exists_dist_lt
        ⟨V q,q,rfl⟩ (show 0 < (1/2:ℝ)^n by positivity)
      refine ⟨i,?_⟩
      rw [he, show V (p i) = (d i).val from (d i).property.choose_spec]
      exact hi
    let k (n : ℕ) (q : α) := Nat.find (cover n q)
    have hk (n : ℕ) : Measurable (k n) := by
      apply measurable_find (cover n)
      intro i
      apply measurableSet_lt _ measurable_const
      have hg : Measurable (fun z : α × β => (f z.1 z.2 - f (p i) z.2)^2) :=
        (hf.sub (hf.comp (measurable_const.prodMk measurable_snd))).pow_const 2
      have heq : (fun q => dist (X q) (X (p i))) =
          (fun q => Real.sqrt (∫ z, (f q z - f (p i) z)^2 ∂ν)) := by
        funext q; rw [← hd, Real.sqrt_sq dist_nonneg]
      rw [heq]
      exact Real.continuous_sqrt.measurable.comp
        (hg.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
    apply stronglyMeasurable_of_tendsto (f := fun n => (X ∘ p) ∘ k n) atTop
      (fun n => StronglyMeasurable.of_discrete.comp_measurable (hk n))
    apply tendsto_pi_nhds.mpr
    intro q
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm _ _).trans_le (Nat.find_spec (cover n q)).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
end SheTheorem.HilbertIntegral
