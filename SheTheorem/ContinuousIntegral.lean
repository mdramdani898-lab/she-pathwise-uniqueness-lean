module
public import SheTheorem.WalshMaximal

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)

private def native (r : GridRep P F) (t : ℝ≥0) := r.grid.field r.data t

omit [IsProbabilityMeasure P] in
private theorem native_eq (r : GridRep P F) :
    zeroExtendField (native r) = r.grid.productField r.data := by
  funext p
  by_cases ht : 0 ≤ p.1
  · simp [zeroExtendField,ht,native,ElementaryGrid.productField]
  · unfold ElementaryGrid.productField ElementaryGrid.field
    rw [show zeroExtendField (native r) p = 0 by simp [zeroExtendField,ht]]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro i _
    apply indicator_of_notMem
    intro h
    exact ht ((r.grid.left i).coe_nonneg.trans h.1.le)

private theorem clipped_class (r : GridRep P F) (t : ℝ≥0) :
    let h := r.grid.predictable_field r.data
    let hf : MemLp (zeroExtendField (native r)) 2 (volume.prod (P.prod volume)) :=
      native_eq r ▸ r.grid.field_memLp r.data
    integralUpTo W h hf t =
      (GridRep.mk r.count (r.grid.clipped 0 t) (r.grid.clippedData 0 t r.data)).value W := by
  dsimp only
  apply predictableIntegral_grid
  filter_upwards [] with p
  change zeroExtendField _ p = (r.grid.clipped 0 t).field _ p.1 p.2.1 p.2.2
  rw [r.grid.clipped_field 0 t bot_le]
  by_cases ht : 0 ≤ p.1
  · have he : p.1.toNNReal ∈ Ioc 0 t ↔ p.1 ∈ Ioc (0:ℝ) (t:ℝ) := by
      simp only [mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, NNReal.coe_zero, Real.coe_toNNReal _ ht]
    simp [zeroExtendField,timeWindow,ht, indicator,he,Real.coe_toNNReal _ ht]
  · simp [zeroExtendField,ht,indicator,mem_Ioc, (lt_of_not_ge ht).not_gt]

theorem gridNoisePath_condExp (r : GridRep P F) (t : ℝ≥0) :
    (fun ω => gridNoisePath W r.grid r.data ω t) =ᵐ[P] P[(r.value W : Ω → ℝ) | F t] := by
  let h : PredictableField F (native r) := r.grid.predictable_field r.data
  have hf : MemLp (zeroExtendField (native r)) 2 (volume.prod (P.prod volume)) := by
    rw [native_eq]; exact r.grid.field_memLp r.data
  let T := max t (Finset.univ.sup r.grid.right)
  have ht : t ≤ T := le_max_left ..
  have hR (i) : r.grid.right i ≤ T :=
    (Finset.le_sup (f := r.grid.right) (Finset.mem_univ i)).trans (le_max_right ..)
  have hterminal : integralUpTo W h hf T = r.value W := by
    apply predictableIntegral_grid
    filter_upwards [] with p
    by_cases hp : p.1.toNNReal ∈ Ioc 0 T
    · simpa [zeroExtendField,timeWindow,hp] using congrFun (native_eq r) p
    · have hz : r.grid.productField r.data p = 0 := by
        unfold ElementaryGrid.productField ElementaryGrid.field
        apply Finset.sum_eq_zero
        intro i _
        apply indicator_of_notMem
        intro ha
        have hpos := (r.grid.left i).coe_nonneg.trans_lt ha.1
        apply hp
        constructor
        · exact Real.toNNReal_pos.mpr hpos
        · exact_mod_cast (show (p.1.toNNReal : ℝ) ≤ T by rw [Real.coe_toNNReal _ hpos.le]; exact ha.2.trans (hR i))
      simp [zeroExtendField,timeWindow,hp,hz]
  have hversion (v : ℝ≥0) : (fun ω => gridNoisePath W r.grid r.data ω v) =ᵐ[P]
      (integralUpTo W h hf v : Ω → ℝ) := by
    have hv : integralUpTo W h hf v = _ := clipped_class W r v
    rw [hv]
    exact (gridNoisePath_ae W r.grid r.data v).trans
      ((r.grid.clipped 0 v).memLp_integral _ W).coeFn_toLp.symm
  have he := integralProcess_ae W h hf T
  rw [hterminal] at he
  exact (hversion t).trans ((integralProcess_ae W h hf t).trans
    (((integralProcess_martingale W h hf).2 t T ht).symm.trans (condExp_congr_ae he.symm)))

theorem gridValue_mem_continuousCondExp (r : GridRep P F) :
    r.value W ∈ continuousCondExp P F :=
  ⟨_, gridNoisePath_condExp W r, gridNoisePath_continuous W r.grid r.data⟩

variable {H : ℝ≥0 → Ω → ℝ → ℝ} (h : PredictableField F H)
variable (hf : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume)))

/-- Continuous modification on the original space, for arbitrary square-integrable fields. -/
theorem exists_continuous_integral :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Y t =ᵐ[P] integralProcess W h hf t) ∧
      ∀ ω, Continuous (fun t => Y t ω) := by
  let A := elementarySubspace P F
  let inc := Submodule.inclusion A.le_topologicalClosure
  have hd : DenseRange inc := denseElementary
  let x : A.topologicalClosure := ⟨hf.toLp _, h.mem_closure hf⟩
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp (hd x)
  choose e he using hu
  let r (k : ℕ) := representative (e k)
  have hv (k) : closureIntegral W (u k) = (r k).value W := by
    rw [← he, show closureIntegral W (inc (e k)) = _ from closureIntegral_elementary W (e k)]
    rfl
  have hterm := (closureIntegral W).continuous.continuousAt.tendsto.comp hl
  have hmem : closureIntegral W x ∈ continuousCondExp P F :=
    (isClosed_continuousCondExp F).mem_of_tendsto hterm (.of_forall fun k => by
      simpa [Function.comp_def,hv] using gridValue_mem_continuousCondExp W (r k))
  obtain ⟨Y,hY,hC⟩ := hmem
  refine ⟨Y, fun t => ?_, hC⟩
  let L := (lpMeas ℝ ℝ (F t) 2 P).subtypeL.comp (condExpL2 ℝ ℝ (F.le t))
  have hL (v : Lp ℝ 2 P) : (L v : Ω → ℝ) =ᵐ[P] P[(v : Ω → ℝ) | F t] := by
    simpa [L] using (Lp.memLp v).condExpL2_ae_eq_condExp (𝕜 := ℝ) (F.le t)
  have gridEq (k) : (L (closureIntegral W (u k)) : Ω → ℝ) =ᵐ[P]
      ((r k).grid.clipped 0 t).integral ((r k).grid.clippedData 0 t (r k).data) W := by
    rw [hv]
    exact (hL _).trans ((gridNoisePath_condExp W (r k) t).symm.trans (gridNoisePath_ae W _ _ t))
  let R (k : ℕ) : GridRep P F := ⟨(r k).count, (r k).grid.clipped 0 t,
    (r k).grid.clippedData 0 t (r k).data⟩
  have hfield (k) : (r k).field = (u k).val := (representative_spec (e k)).trans (congrArg Subtype.val (he k))
  have hfields : Tendsto (fun k => (r k).field) atTop (𝓝 (hf.toLp _)) := by
    simpa only [hfield] using (tendsto_subtype_rng.mp hl)
  let B := {p : ℝ × Ω × ℝ | p.1 ∈ Ioc (0:ℝ) (t:ℝ)}
  have hm : MeasurableSet B := measurable_fst measurableSet_Ioc
  have cut (k) : (R k).grid.productField (R k).data = B.indicator ((r k).grid.productField (r k).data) :=
    funext fun p => (r k).grid.clipped_field 0 t bot_le _ p.1 p.2.1 p.2.2
  have cutH : zeroExtendField (timeWindow 0 t H) = B.indicator (zeroExtendField H) := by
    funext p
    by_cases hp : 0 ≤ p.1
    · have heq : p.1.toNNReal ∈ Ioc 0 t ↔ p.1 ∈ Ioc (0:ℝ) (t:ℝ) := by
        simp only [mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, NNReal.coe_zero, Real.coe_toNNReal _ hp]
      simp [B, indicator, zeroExtendField, timeWindow, hp, heq]
    · simp [B, indicator, zeroExtendField, hp]
  have hc : Tendsto (fun k => (R k).field) atTop (𝓝 ((timeWindow_memLp hf 0 t).toLp _)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun k => (R k).grid.field_memLp (R k).data)
      _ (timeWindow_memLp hf 0 t)).mpr
    have hl' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun k => (r k).grid.field_memLp (r k).data)
      _ hf).mp hfields
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl' (fun _ => bot_le)
    intro k
    dsimp only
    rw [cut, cutH, Pi.sub_def, ← Set.indicator_sub]
    exact eLpNorm_indicator_le _ hm.nullMeasurableSet
  have hvlim := (closureIntegral W).continuous.continuousAt.tendsto.comp
    (tendsto_subtype_rng.mpr hc : Tendsto (fun k => inc (R k).element) atTop
      (𝓝 ⟨_, (h.timeWindow 0 t).mem_closure (timeWindow_memLp hf 0 t)⟩))
  have hvals : Tendsto (fun k => (R k).value W) atTop (𝓝 (integralUpTo W h hf t)) := by
    have hinc (k) : closureIntegral W (inc (R k).element) = (R k).value W := closureIntegral_grid W _
    simpa only [Function.comp_def,hinc,integralUpTo,predictableIntegral] using hvlim
  have hcls (k) : L (closureIntegral W (u k)) = (R k).value W :=
    Lp.ext ((gridEq k).trans (((R k).grid.memLp_integral (R k).data W).coeFn_toLp.symm))
  have hEq : L (closureIntegral W x) = integralUpTo W h hf t :=
    tendsto_nhds_unique (by simpa only [Function.comp_def,hcls] using
      L.continuous.continuousAt.tendsto.comp hterm) hvals
  exact (hY t).trans ((hL _).symm.trans (hEq ▸ integralProcess_ae W h hf t))

theorem exists_continuous_integral_martingale [F.IsComplete P] :
    ∃ Y : ℝ≥0 → Ω → ℝ, Martingale Y F P ∧ (∀ t, Y t =ᵐ[P] integralProcess W h hf t) ∧
      ∀ ω, Continuous (fun t => Y t ω) := by
  obtain ⟨Y,hY,hC⟩ := exists_continuous_integral W h hf
  have hM := integralProcess_martingale W h hf
  refine ⟨Y, ⟨fun t => Measurable.stronglyMeasurable ?_, fun s t hst =>
    (condExp_congr_ae (hY t)).trans ((hM.2 s t hst).trans (hY s).symm)⟩, hY, hC⟩
  intro S hS
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) ((hM.1 t).measurable hS)
  filter_upwards [hY t] with ω he
  exact show Y t ω ∈ S ↔ integralProcess W h hf t ω ∈ S from by rw [he]

end SheTheorem
