module
public import SheTheorem.Linear.SmoothGraph

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear.Smooth
open WeightedConvolution


variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} (W : WhiteNoise P F) (ε : ℝ≥0) {H : SolutionField Ω}

abbrev inputs := (sums W ε).map (LinearMap.fst ℝ (FieldL2 P) (Lp ℝ 2 P))

private theorem has_block {B : Set (ℝ × Ω × ℝ)} (hB : B ∈ predictableBlocks F) :
    HasIndicator (inputs W ε).topologicalClosure B := by
  obtain ⟨ms,fs,_⟩ := hasIndicator_block (P := P) hB
  obtain ⟨s,t,hst,A,hA,D,rfl⟩ := hB
  refine ⟨ms,fs,(inputs W ε).le_topologicalClosure ?_⟩
  let p : FieldL2 P × Lp ℝ 2 P := ((block_mem (P := P) hst hA D).toLp _,
    restrictL2 (F.le s _ hA) (M W ε D t - M W ε D s))
  have hp : p ∈ generators W ε := ⟨s,t,hst,A,hA,D,rfl⟩
  refine ⟨p,Submodule.subset_span hp,?_⟩
  apply Lp.ext
  refine (block_mem (P := P) hst hA D).coeFn_toLp.trans ?_
  rw [block_eq]
  exact (indicatorConstLp_coeFn (p := 2) (hs := ms) (hμs := fs) (c := (1 : ℝ))).symm

private theorem generated (n : ℕ) {s : Set (ℝ × Ω × ℝ)}
    (hs : MeasurableSet[MeasurableSpace.generateFrom (predictableBlocks F)] s) :
    HasIndicator (inputs W ε).topologicalClosure (positiveBox Ω n ∩ s) := by
  have hb := positiveBox_mem_blocks F n
  apply hasIndicator_inter_of_generateFrom (Submodule.isClosed_topologicalClosure _)
    (predictableBlocks_isPiSystem F) (has_block W ε hb) _ hs
  intro t ht
  rcases (positiveBox Ω n ∩ t).eq_empty_or_nonempty with he | hn
  · rw [he]
    exact HasIndicator.empty
  · exact has_block W ε (predictableBlocks_isPiSystem F _ hb _ ht hn)

private theorem native (n : ℕ)
    {S : Set ((ℝ≥0 × Ω) × ℝ)} (hS : MeasurableSet[F.predictable.prod inferInstance] S) :
    HasIndicator (inputs W ε).topologicalClosure
      (positiveBox Ω n ∩ nativeCoordinates ⁻¹' S) := by
  obtain ⟨T,hT,he⟩ := measurable_nativeCoordinates_box F n hS
  have eq : positiveBox Ω n ∩ nativeCoordinates ⁻¹' S = positiveBox Ω n ∩ T := by
    ext p
    by_cases hp : p ∈ positiveBox Ω n
    · have hh := Set.ext_iff.mp he (⟨p,hp⟩ : positiveBox Ω n)
      exact and_congr_right fun _ => hh.symm
    · simp [hp]
  rw [eq]
  exact generated W ε n hT

private theorem boxed (h : PredictableField F H)
    (hf : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume))) (n : ℕ) :
    (hf.indicator (measurableSet_positiveBox n).nullMeasurableSet).toLp _ ∈
      (inputs W ε).topologicalClosure := by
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
  exact native W ε n (h hs)

theorem inputs_dense (h : PredictableField F H)
    (hf : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume))) :
    hf.toLp _ ∈ (inputs W ε).topologicalClosure := by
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
  exact boxed W ε h hf n


/-- The integral against M is the limit of elementary M sums, independent of
the approximating sequence in the full predictable L² norm. -/
def Approximates (u : FieldL2 P) (y : Lp ℝ 2 P) : Prop :=
  ∃ p : ℕ → FieldL2 P × Lp ℝ 2 P, (∀ n, p n ∈ sums W ε) ∧
    Tendsto (fun n => (p n).1) atTop (𝓝 u) ∧ Tendsto (fun n => (p n).2) atTop (𝓝 y)

theorem sums_limit (h : PredictableField F H) (hf : MemLp (zeroExtendField H) 2 (noiseMeasure P))
    (p : ℕ → FieldL2 P × Lp ℝ 2 P) (hp : ∀ n, p n ∈ sums W ε)
    (ht : Tendsto (fun n => (p n).1) atTop (𝓝 (hf.toLp _))) :
    Tendsto (fun n => (p n).2) atTop (𝓝 (value W ε h hf)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hd (n : ℕ) : dist (p n).2 (value W ε h hf) ≤ dist (p n).1 (hf.toLp _) :=
    graph_dist W ε (p := p n) (q := (hf.toLp _,value W ε h hf))
      (sums_le W ε (hp n)) (value_compatible W ε h hf)
  exact squeeze_zero (fun _ => dist_nonneg) hd (tendsto_iff_dist_tendsto_zero.mp ht)

/-- Equation (28). The left side only mentions linear combinations of the
set martingale increments with past event indicators. -/
theorem equation28 (h : PredictableField F H) (hf : MemLp (zeroExtendField H) 2 (noiseMeasure P))
    (y : Lp ℝ 2 P) :
    Approximates W ε (hf.toLp _) y ↔
      y = predictableIntegral W (pred ε h) (mem ε h hf) := by
  constructor
  · rintro ⟨p,hp,ht,hy⟩
    exact tendsto_nhds_unique hy (sums_limit W ε h hf p hp ht)
  rintro rfl
  have hx : hf.toLp _ ∈ closure (inputs W ε : Set (FieldL2 P)) := inputs_dense W ε h hf
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hx
  choose p hp he using hu
  have hl : Tendsto (fun n => (p n).1) atTop (𝓝 (hf.toLp _)) := ht.congr fun n => (he n).symm
  exact ⟨p,hp,hl,sums_limit W ε h hf p hp hl⟩

end SheTheorem.Linear.Smooth
