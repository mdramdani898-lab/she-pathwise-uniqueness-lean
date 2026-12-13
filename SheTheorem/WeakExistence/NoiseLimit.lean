module
public import SheTheorem.WeakExistence.NaturalCode
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SheTheorem.JointLaw
open Picard

variable {Ξ G : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    [TopologicalSpace G] [NormalSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] [μ.WeaklyRegular]
    {Z : ℕ → Ξ → G} {X : Ξ → G}

omit [NormalSpace G] [μ.WeaklyRegular] in
private theorem pull_bcf (hz : ∀ i, MeasurePreserving (Z i) Q μ)
    (hx : MeasurePreserving X Q μ)
    (ht : ∀ᵐ u ∂Q, Tendsto (fun i => Z i u) atTop (𝓝 (X u))) (g : G →ᵇ ℝ) :
    let f := BoundedContinuousFunction.toLp 2 μ ℝ g
    Tendsto (fun i => Lp.compMeasurePreserving (Z i) (hz i) f) atTop
      (𝓝 (Lp.compMeasurePreserving X hx f)) := by
  intro f
  let F (i) := Lp.compMeasurePreserving (Z i) (hz i) f
  let U := Lp.compMeasurePreserving X hx f
  let B (i : ℕ) (u : Ξ) := (g (Z i u) - g (X u)) ^ 2
  have hB : Tendsto (fun i => ∫ u, B i u ∂Q) atTop (𝓝 0) := by
    have e : (0 : ℝ) = ∫ _ : Ξ, (0 : ℝ) ∂Q := by simp
    rw [e]
    apply tendsto_integral_filter_of_norm_le_const
    · exact Eventually.of_forall fun i => (((g.continuous.measurable.comp (hz i).measurable).sub
        (g.continuous.measurable.comp hx.measurable)).pow_const 2).aestronglyMeasurable
    · refine ⟨(‖g‖+‖g‖)^2,Eventually.of_forall fun i => ae_of_all _ fun u => ?_⟩
      unfold B
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans
        (add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _))) _
    · filter_upwards [ht] with u hu
      simpa [B,Function.comp_def] using
        ((((g.continuous.tendsto _).comp hu).sub (tendsto_const_nhds (x:=g (X u)))).pow 2)
  have hd (i : ℕ) : dist (F i) U = √(∫ u, B i u ∂Q) := by
    rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg (F i - U)),← real_inner_self_eq_norm_sq,L2.inner_def]
    congr 1
    apply integral_congr_ae
    have hg := BoundedContinuousFunction.coeFn_toLp 2 μ ℝ g
    have hi : ⇑(F i) =ᵐ[Q] g ∘ Z i := (Lp.coeFn_compMeasurePreserving f (hz i)).trans
      ((hz i).quasiMeasurePreserving.ae_eq_comp hg)
    have hu : ⇑U =ᵐ[Q] g ∘ X := (Lp.coeFn_compMeasurePreserving f hx).trans
      (hx.quasiMeasurePreserving.ae_eq_comp hg)
    filter_upwards [Lp.coeFn_sub (F i) U,hi,hu] with u h1 h2 h3
    simp only [h1,Pi.sub_apply,h2,h3,B,Real.inner_apply,sq,Function.comp_apply]
  apply tendsto_iff_dist_tendsto_zero.mpr
  change Tendsto (fun i => dist (F i) U) atTop (𝓝 0)
  simpa only [hd,Real.sqrt_zero] using hB.sqrt

/-- An arbitrary L² observable of a fixed marginal converges in L² in the
coupling. The decoder itself need not be continuous. -/
theorem pull_limit (hz : ∀ i, MeasurePreserving (Z i) Q μ)
    (hx : MeasurePreserving X Q μ)
    (ht : ∀ᵐ u ∂Q, Tendsto (fun i => Z i u) atTop (𝓝 (X u))) (f : Lp ℝ 2 μ) :
    Tendsto (fun i => Lp.compMeasurePreserving (Z i) (hz i) f) atTop
      (𝓝 (Lp.compMeasurePreserving X hx f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε / 3 := by positivity
  obtain ⟨g,hg⟩ := (BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).exists_dist_lt f hp
  let b := BoundedContinuousFunction.toLp 2 μ ℝ g
  filter_upwards [Metric.tendsto_nhds.mp (pull_bcf hz hx ht g) _ hp] with i hi
  apply lt_of_le_of_lt (dist_triangle4 _ (Lp.compMeasurePreserving _ (hz i) b)
    (Lp.compMeasurePreserving _ hx b) _)
  rw [(Lp.isometry_compMeasurePreserving (hz i)).dist_eq,
    (Lp.isometry_compMeasurePreserving hx).dist_eq,dist_comm b f]
  change dist f b < ε / 3 at hg
  change dist (Lp.compMeasurePreserving _ (hz i) b) (Lp.compMeasurePreserving _ hx b) < ε / 3 at hi
  linarith


variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] {W : WhiteNoise P F}

theorem reconstruct_limit [Q.IsComplete] {V : ℕ → Ξ → State} {B : Ξ → State}
    (hv : ∀ i, Measurable (V i)) (hb : Measurable B)
    (ht : ∀ᵐ u ∂Q, Tendsto (fun i => V i u) atTop (𝓝 (B u)))
    (hn : ∀ i, SameNoise W Q (fun u => (V i u).2)) (hd : SameNoise W Q (fun u => (B u).2))
    (hi : ∀ i, Compatible Q (V i)) (hc : Compatible Q B) (A : NoiseSet) :
    Tendsto (fun i => rv (reconstruct (hv i) (hn i) (hi i)) A) atTop
      (𝓝 (rv (reconstruct hb hd hc) A)) := by
  let ν := P.map (code W)
  have hm : Measurable (code W) := noiseCoordinates_measurable W dictionary
  have : IsProbabilityMeasure ν := ⟨by simp [ν,Measure.map_apply hm]⟩
  have hf : MemLp (decode W A) 2 ν :=
    (memLp_map_measure_iff (decode_measurable W A).aestronglyMeasurable hm.aemeasurable).mpr
      ((W.secondMoment A).1.ae_eq (decode_ae W A).symm)
  let f := hf.toLp (decode W A)
  have mp {Y : Ξ → State} (hy : Measurable Y) (hn : SameNoise W Q (fun u => (Y u).2)) :
      MeasurePreserving (fun u => (Y u).2) Q ν := ⟨hy.snd,hn⟩
  have eq {Y : Ξ → State} (hy : Measurable Y) (hn : SameNoise W Q (fun u => (Y u).2))
      (hi : Compatible Q Y) : rv (reconstruct hy hn hi) A =
        Lp.compMeasurePreserving _ (mp hy hn) f := by
    apply Lp.ext
    exact ((reconstruct hy hn hi).secondMoment A).1.coeFn_toLp.trans
      (((Lp.coeFn_compMeasurePreserving f (mp hy hn)).trans
        ((mp hy hn).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)).symm)
  simp_rw [eq]
  exact pull_limit (fun i => mp (hv i) (hn i)) (mp hb hd) (ht.mono fun _ h => (continuous_snd.tendsto _).comp h) f

omit [IsProbabilityMeasure Q] [F.IsComplete P] in
theorem initial_limit {V : ℕ → Ξ → State} {B : Ξ → State} {Y : ℕ → Ω → FieldPath} {f : CTem}
    (hv : ∀ i, Measurable (V i)) (hy : ∀ i, Measurable (Y i)) (hw : Measurable (code W))
    (he : ∀ i, Q.map (V i) = P.map (fun ω => (Y i ω,code W ω)))
    (ht : ∀ᵐ u ∂Q, Tendsto (fun i => V i u) atTop (𝓝 (B u)))
    (h0 : ∀ i ω, Y i ω 0 = f) :
    ∀ᵐ u ∂Q, (∀ i, (V i u).1 0 = f) ∧ (B u).1 0 = f := by
  have hs : IsClosed {z : State | z.1 0 = f} :=
    isClosed_eq ((continuous_eval_const 0).comp continuous_fst) continuous_const
  have ha (i) : ∀ᵐ u ∂Q, (V i u).1 0 = f := by
    apply (ae_map_iff (hv i).aemeasurable hs.measurableSet).mp
    rw [he]
    exact (ae_map_iff ((hy i).prodMk hw).aemeasurable hs.measurableSet).mpr
      (ae_of_all _ (h0 i))
  filter_upwards [ae_all_iff.mpr ha,ht] with u hu ht'
  exact ⟨hu,hs.mem_of_tendsto ht' (Eventually.of_forall hu)⟩

end SheTheorem.JointLaw
