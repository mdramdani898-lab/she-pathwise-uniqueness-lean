module
public import SheTheorem.WeakExistence.CoupledNoise
public import SheTheorem.StrongExistence.LawTransfer

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw
open Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {Y : Ω → FieldPath}

/-- On the Borel path space, no completion is needed to approximate an integrand.
Right continuation allows the use of the same energy stops in every realization. -/
def fieldHistory : Filtration ℝ≥0 (inferInstance : MeasurableSpace FieldPath) where
  seq s := ⨆ (t : ℝ≥0) (_ : t ≤ s) (x : ℝ),
    MeasurableSpace.comap (fun p : FieldPath => p t x) inferInstance
  mono' _ _ h := iSup_le fun t => iSup_le fun ht =>
    le_iSup₂_of_le t (ht.trans h) le_rfl
  le' _ := iSup_le fun t => iSup_le fun _ => iSup_le fun x =>
    (CTem.continuous_joint_eval.comp ((continuous_eval_const t).prodMk
      (continuous_const (y:=x)))).measurable.comap_le

abbrev pathF := fieldHistory.rightCont

theorem canonical_predictable : PredictableField pathF (readPath id) := by
  apply Strip.predictable_of_continuous
  · exact fun p => CTem.continuous_path_eval p.continuous
  intro t x
  apply measurable_iff_comap_le.mpr
  apply le_trans _ (fieldHistory.le_rightCont t)
  unfold fieldHistory
  exact le_iSup₂_of_le t le_rfl (le_iSup_of_le x le_rfl)

variable [F.IsRightContinuous]
theorem path_meas (hy : PredictableField F (readPath Y)) (s : ℝ≥0) :
    Measurable[F s, pathF s] Y := by
  intro S hS
  apply Filtration.IsRightContinuous.measurableSet
  rw [Filtration.rightCont_eq]
  refine MeasurableSpace.measurableSet_iInf.mpr fun r =>
    MeasurableSpace.measurableSet_iInf.mpr fun hr => ?_
  have hu : fieldHistory r ≤ MeasurableSpace.map Y (F r) := by
    refine iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_
    rintro _ ⟨S,hS,rfl⟩
    have hm := hy.measurable_section t
    let : MeasurableSpace Ω := F t
    exact ((hm.comp (measurable_id.prodMk (measurable_const (a:=x)))).mono (F.mono ht) le_rfl) hS
  exact hu _ ((show pathF s ≤ fieldHistory r from by
    rw [pathF,Filtration.rightCont_eq]; exact iInf₂_le r hr) _ hS)

variable {μ : Measure FieldPath} [IsProbabilityMeasure μ]

def pullGrid (hy : PredictableField F (readPath Y)) (hp : MeasurePreserving Y P μ)
    (a : GridRep μ pathF) : GridRep P F where
  count := a.count
  grid := a.grid
  data i := {
    count := (a.data i).count
    cell := (a.data i).cell
    coeff := fun j => (a.data i).coeff j ∘ Y
    measurable := fun j => ((a.data i).measurable j).comp (path_meas hy _)
    squareIntegrable := fun j => ((a.data i).squareIntegrable j).comp_measurePreserving hp
  }

def pullField (Y : Ω → FieldPath) (H : SolutionField FieldPath) : SolutionField Ω :=
  fun t ω x => H t (Y ω) x

omit [F.IsRightContinuous] [IsProbabilityMeasure μ] in
theorem plane_mp (hp : MeasurePreserving Y P μ) :
    MeasurePreserving (Prod.map (id : ℝ → ℝ) (Prod.map Y (id : ℝ → ℝ)))
      (volume.prod (P.prod volume)) (volume.prod (μ.prod volume)) :=
  (MeasurePreserving.id _).prod (hp.prod (MeasurePreserving.id _))

omit [F.IsRightContinuous] [IsProbabilityMeasure μ] in
theorem plane_mem {H : SolutionField FieldPath} (hp : MeasurePreserving Y P μ)
    (h : PredictableField pathF H) :
    MemLp (zeroExtendField H) 2 (volume.prod (μ.prod volume)) ↔
    MemLp (zeroExtendField (pullField Y H)) 2 (volume.prod (P.prod volume)) := by
  have hm := memLp_map_measure_iff (p:=2) (μ:=(volume : Measure ℝ).prod (P.prod (volume : Measure ℝ))) h.measurable_zeroExtend.aestronglyMeasurable
    (plane_mp hp).measurable.aemeasurable
  rw [(plane_mp hp).map_eq] at hm
  exact hm

theorem grid_limit {H : SolutionField FieldPath} (W : WhiteNoise P F)
    (hy : PredictableField F (readPath Y)) (hp : MeasurePreserving Y P μ)
    (hm : MemLp (zeroExtendField H) 2 (volume.prod (μ.prod volume)))
    (h : PredictableField F (pullField Y H))
    (hm' : MemLp (zeroExtendField (pullField Y H)) 2 (volume.prod (P.prod volume)))
    {a : ℕ → GridRep μ pathF} (ha : Tendsto (fun n => (a n).field) atTop (𝓝 (hm.toLp _))) :
    Tendsto (fun n => (pullGrid hy hp (a n)).value W) atTop
      (𝓝 (predictableIntegral W h hm')) := by
  let T := Lp.compMeasurePreserving (p:=2) (E:=ℝ) _ (plane_mp hp)
  have hg (n) : T (a n).field = (pullGrid hy hp (a n)).field := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving _ (plane_mp hp)).trans
      (((plane_mp hp).quasiMeasurePreserving.ae_eq_comp
        ((a n).grid.field_memLp (a n).data).coeFn_toLp).trans
        ((pullGrid hy hp (a n)).grid.field_memLp (pullGrid hy hp (a n)).data).coeFn_toLp.symm)
  have he : T (hm.toLp _) = hm'.toLp _ := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving _ (plane_mp hp)).trans
      (((plane_mp hp).quasiMeasurePreserving.ae_eq_comp hm.coeFn_toLp).trans hm'.coeFn_toLp.symm)
  have hl : Tendsto (fun n => T (a n).field) atTop (𝓝 (T (hm.toLp _))) :=
    (Lp.isometry_compMeasurePreserving (plane_mp hp)).continuous.continuousAt.tendsto.comp ha
  simp_rw [hg,he] at hl
  have hc := (closureIntegral W).continuous.continuousAt.tendsto.comp
    (tendsto_subtype_rng.mpr hl :
      Tendsto (fun n => Submodule.inclusion (elementarySubspace P F).le_topologicalClosure
        (pullGrid hy hp (a n)).element) atTop (𝓝 ⟨_, h.mem_closure hm'⟩))
  simpa only [Function.comp_def,closureIntegral_grid,predictableIntegral] using hc

end SheTheorem.JointLaw
