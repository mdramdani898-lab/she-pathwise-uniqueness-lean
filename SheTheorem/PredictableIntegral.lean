module

public import SheTheorem.NativePredictableBox
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {B : Set α}

private def mask (hB : MeasurableSet B) (g : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  ((Lp.memLp g).indicator hB.nullMeasurableSet).toLp (B.indicator g)

private theorem mask_add (hB : MeasurableSet B) (g k : Lp ℝ 2 μ) :
    mask hB (g+k) = mask hB g + mask hB k := by
  apply Lp.ext
  filter_upwards [((Lp.memLp (g+k)).indicator hB.nullMeasurableSet).coeFn_toLp,
    Lp.coeFn_add g k, Lp.coeFn_add (mask hB g) (mask hB k),
    ((Lp.memLp g).indicator hB.nullMeasurableSet).coeFn_toLp,
    ((Lp.memLp k).indicator hB.nullMeasurableSet).coeFn_toLp] with x ha hab hc hg hk
  change mask hB (g+k) x = _
  rw [hc]
  change _ = mask hB g x + mask hB k x
  unfold mask
  rw [ha,hg,hk]
  by_cases hx : x ∈ B
  · simpa only [indicator_of_mem hx, Pi.add_apply] using hab
  · simp [hx]

private theorem continuous_mask (hB : MeasurableSet B) :
    Continuous (mask (μ := μ) hB) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro g k
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (mask hB g) (mask hB k), Lp.coeFn_sub g k,
    ((Lp.memLp g).indicator hB.nullMeasurableSet).coeFn_toLp,
    ((Lp.memLp k).indicator hB.nullMeasurableSet).coeFn_toLp] with x h1 h2 hg hk
  rw [h1,h2]
  change ‖mask hB g x - mask hB k x‖ ≤ _
  unfold mask
  rw [hg,hk]
  by_cases hx : x ∈ B <;> simp [hx]

/-- Restrict an L² class to a measurable event. -/
def restrictL2 (hB : MeasurableSet B) (g : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  ((Lp.memLp g).indicator hB.nullMeasurableSet).toLp (B.indicator g)

theorem continuous_restrictL2 (hB : MeasurableSet B) :
    Continuous (restrictL2 (μ := μ) hB) := continuous_mask hB

theorem restrictL2_ae (hB : MeasurableSet B) (g : Lp ℝ 2 μ) :
    (restrictL2 hB g : α → ℝ) =ᵐ[μ] B.indicator g :=
  ((Lp.memLp g).indicator hB.nullMeasurableSet).coeFn_toLp

/-- Closed subspace membership for a boxed field from all its boxed Borel level sets. -/
theorem boxedField_mem_of_indicators {V : Submodule ℝ (Lp ℝ 2 μ)}
    (hc : IsClosed (V : Set (Lp ℝ 2 μ))) (hB : MeasurableSet B) {f : α → ℝ}
    (hm : Measurable f) (hf : MemLp f 2 μ)
    (hi : ∀ S : Set ℝ, MeasurableSet S → HasIndicator V (B ∩ f ⁻¹' S)) :
    (hf.indicator hB.nullMeasurableSet).toLp _ ∈ V := by
  let ν := μ.map f
  have hp : MeasurePreserving f μ ν := ⟨hm,rfl⟩
  let T := Lp.compMeasurePreserving (p := 2) (E := ℝ) f hp
  have hall (g : Lp ℝ 2 ν) : mask hB (T g) ∈ V := by
    apply Lp.induction (by norm_num) (fun k => mask hB (T k) ∈ V) _ _ _ g
    · intro c S hs hfin
      obtain ⟨ms,fs,hsV⟩ := hi S hs
      apply (show mask hB (T (Lp.simpleFunc.indicatorConst 2 hs hfin.ne c)) =
        c • indicatorConstLp 2 ms fs (1 : ℝ) from ?_) ▸ V.smul_mem c hsV
      dsimp only [T, Lp.simpleFunc.coe_indicatorConst]
      rw [Lp.indicatorConstLp_compMeasurePreserving]
      apply Lp.ext
      have hfin' : μ (f ⁻¹' S) ≠ ∞ := by rw [hp.measure_preimage hs.nullMeasurableSet]; exact hfin.ne
      let k := indicatorConstLp 2 (hs.preimage hm) hfin' c
      change mask hB k =ᵐ[μ] _
      unfold mask
      filter_upwards [((Lp.memLp k).indicator hB.nullMeasurableSet).coeFn_toLp, indicatorConstLp_coeFn (p := 2) (c := c)
        (hs := hs.preimage hm) (μ := μ) (hμs := hfin'),
        Lp.coeFn_smul c (indicatorConstLp 2 ms fs (1 : ℝ)),
        indicatorConstLp_coeFn (p := 2) (c := (1 : ℝ)) (hs := ms) (hμs := fs)]
        with x h1 h2 h3 h4
      rw [h1,h3]
      by_cases hb : x ∈ B <;> by_cases hx : f x ∈ S <;>
        simp_all [k, Set.indicator, Pi.smul_apply]
    · intro a b ha hb _ haV hbV
      rw [map_add, mask_add]
      exact V.add_mem haV hbV
    · exact hc.preimage ((continuous_mask hB).comp (Lp.isometry_compMeasurePreserving hp).continuous)
  have hid : MemLp id 2 ν := (memLp_map_measure_iff measurable_id.aestronglyMeasurable
    hm.aemeasurable).2 hf
  have he : mask hB (T (hid.toLp id)) = (hf.indicator hB.nullMeasurableSet).toLp _ := by
    apply MemLp.toLp_congr
    exact hf.coeFn_toLp.indicator
  exact he ▸ hall _

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ≥0 m} {H : ℝ≥0 → Ω → ℝ → ℝ}

theorem measurableSet_positiveBox (n : ℕ) : MeasurableSet (positiveBox Ω n) :=
  measurableSet_Ioc.prod (MeasurableSet.univ.prod measurableSet_Icc)

theorem PredictableField.box_mem_closure (h : PredictableField F H)
    (hf : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume))) (n : ℕ) :
    (hf.indicator (measurableSet_positiveBox n).nullMeasurableSet).toLp _ ∈
      (elementarySubspace P F).topologicalClosure := by
  apply boxedField_mem_of_indicators (Submodule.isClosed_topologicalClosure _) (measurableSet_positiveBox n)
    h.measurable_zeroExtend hf
  intro S hs
  have eq : positiveBox Ω n ∩ zeroExtendField H ⁻¹' S =
      positiveBox Ω n ∩ nativeCoordinates ⁻¹' {p | H p.1.1 p.1.2 p.2 ∈ S} := by
    ext p
    apply and_congr_right
    intro hp
    simp [zeroExtendField, nativeCoordinates, hp.1.1.le]
  rw [eq]
  exact positiveBox_native_indicator F n (h hs)

theorem PredictableField.mem_closure (h : PredictableField F H)
    (hf : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume))) :
    hf.toLp _ ∈ (elementarySubspace P F).topologicalClosure := by
  apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (fieldBox_toLp_tendsto hf)
  apply Eventually.of_forall
  intro n
  have eq : (hf.indicator (measurableSet_fieldBox n).nullMeasurableSet).toLp _ =
      (hf.indicator (measurableSet_positiveBox n).nullMeasurableSet).toLp _ := by
    apply MemLp.toLp_congr
    have hn : ∀ᵐ p ∂(volume.prod (P.prod volume)), p ∉ ({(0 : ℝ)} ×ˢ (univ : Set (Ω × ℝ))) := by
      rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using fieldMeasure_timeSlice P 0
    filter_upwards [hn] with p hp
    have hne : p.1 ≠ 0 := by simpa using hp
    rcases lt_or_gt_of_ne hne with ht | ht
    · simp [Set.indicator, zeroExtendField, ht.not_ge]
    · have he : p ∈ fieldBox Ω n ↔ p ∈ positiveBox Ω n := by
        simp [fieldBox, positiveBox, ht, abs_le, (le_trans (neg_nonpos.mpr (Nat.cast_nonneg n)) ht.le)]
      by_cases hb : p ∈ fieldBox Ω n
      · simp [hb, he.mp hb]
      · simp [hb, he.not.mp hb]
  rw [eq]
  exact h.box_mem_closure hf n

/-- The white-noise integral of a square-integrable predictable field. -/
def predictableIntegral (W : WhiteNoise P F) (h : PredictableField F H)
    (hf : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume))) : Lp ℝ 2 P :=
  closureIntegral W ⟨hf.toLp _, h.mem_closure hf⟩

theorem norm_predictableIntegral (W : WhiteNoise P F) (h : PredictableField F H)
    (hf : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume))) :
    ‖predictableIntegral W h hf‖ = ‖hf.toLp _‖ :=
  (closureIntegral W).norm_map _

theorem predictableIntegral_grid (W : WhiteNoise P F) (h : PredictableField F H)
    (hf : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume))) (r : GridRep P F)
    (he : zeroExtendField H =ᵐ[(volume.prod (P.prod volume))] r.grid.productField r.data) :
    predictableIntegral W h hf = r.value W := by
  apply Eq.trans _ (closureIntegral_grid W r)
  apply congrArg (closureIntegral W)
  exact Subtype.ext (MemLp.toLp_congr hf (r.grid.field_memLp r.data) he)

end SheTheorem
