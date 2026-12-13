module
public import SheTheorem.Linear.Complete
public import SheTheorem.TestMesh
public import SheTheorem.ContinuousIntegral

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear
open WeightedConvolution HilbertIntegral TestMesh

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H B : SolutionField Ω} {s t r : ℝ≥0} {a : ℝ}

/-- Predictable scalar version of a single running integral. The continuous
modification is used only to identify the limit of past adapted samples. -/
theorem past_integral (W : WhiteNoise P F) (h : PredictableField F H)
    (hf : MemLp (zeroExtendField H) 2 (noiseMeasure P)) (T : ℝ≥0) :
    ∃ V : ℝ≥0 → Ω → ℝ, Measurable[F.predictable] (Function.uncurry V) ∧
      ∀ q ∈ Ioc 0 T, (integralUpTo W h hf q : Ω → ℝ) =ᵐ[P] V q := by
  obtain ⟨Y,hY,hc⟩ := exists_continuous_integral W h hf
  let d (n i : ℕ) := (node T n i).toNNReal
  let R (n i : ℕ) (q : ℝ≥0) (ω : Ω) :=
    if d n i = 0 ∨ d n i < q then integralProcess W h hf (d n i) ω else 0
  have hm (n i) : Measurable[F.predictable] (Function.uncurry (R n i)) :=
    Picard.predictable_past ((integralProcess_martingale W h hf).1 (d n i)).measurable
  let k (n : ℕ) (q : ℝ≥0) := idx T n q
  refine ⟨fun q ω => limsup (fun n => R n (k n q) q ω) atTop,?_,?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    apply Measurable.limsup
    intro n
    have hm' : Measurable (fun z : (ℝ≥0 × Ω) × ℕ => R n z.2 z.1.1 z.1.2) :=
      measurable_from_prod_countable_left fun i => hm n i
    exact hm'.comp (measurable_id.prodMk ((measurable_idx T n).comp
      (measurable_coe_nnreal_real.comp Picard.predictable_time)))
  intro q hq
  have hqr : (q:ℝ) ∈ Ioc 0 (T:ℝ) := ⟨hq.1,hq.2⟩
  have hd (n) : d n (k n q) < q := by
    rw [← NNReal.coe_lt_coe,show d n (k n q) = (left T n q).toNNReal from rfl,
      Real.coe_toNNReal _ (bounds n hqr).1]
    exact (bounds n hqr).2.1
  have hl : Tendsto (fun n => d n (k n q)) atTop (𝓝 q) := by
    simpa [Function.comp_def,d,k,left] using (continuous_real_toNNReal.tendsto _).comp (tendsto_ends hqr).1
  filter_upwards [integralProcess_ae W h hf q,hY q,ae_all_iff.mpr
    (fun n => hY (d n (k n q)))] with ω hz hy he
  have ht : Tendsto (fun n => R n (k n q) q ω) atTop (𝓝 (Y q ω)) := by
    apply ((hc ω).continuousAt.tendsto.comp hl).congr
    intro n
    simp only [Function.comp_apply,R,hd n,or_true,ite_true,he n]
  exact (hz.trans hy.symm).trans ht.limsup_eq.symm

/-- Truncating both integrands at the observation time is contractive. -/
theorem past_dist (W : WhiteNoise P F) (h : PredictableField F H) (g : PredictableField F B)
    (hf : MemLp (zeroExtendField H) 2 (noiseMeasure P))
    (hg : MemLp (zeroExtendField B) 2 (noiseMeasure P)) (q : ℝ≥0) :
    dist (integralUpTo W h hf q) (integralUpTo W g hg q) ≤
      dist (predictableIntegral W h hf) (predictableIntegral W g hg) := by
  unfold integralUpTo predictableIntegral
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub,LinearIsometry.norm_map,LinearIsometry.norm_map]
  change ‖(timeWindow_memLp hf 0 q).toLp _ - (timeWindow_memLp hg 0 q).toLp _‖ ≤
    ‖hf.toLp _ - hg.toLp _‖
  rw [← MemLp.toLp_sub,← MemLp.toLp_sub]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [((timeWindow_memLp hf 0 q).sub (timeWindow_memLp hg 0 q)).coeFn_toLp,
    (hf.sub hg).coeFn_toLp] with z hx hy
  rw [hx,hy,Pi.sub_apply,Pi.sub_apply]
  by_cases hz : z.1.toNNReal ∈ Ioc 0 q <;> simp [zeroExtendField,timeWindow,hz]

theorem dictionary {α E : Type*} [MeasurableSpace α] [Nonempty α]
    [NormedAddCommGroup E] {Y : α → E} (hY : StronglyMeasurable Y) :
    ∃ (p : ℕ → α) (k : ℕ → α → ℕ), (∀ n, Measurable (k n)) ∧
      ∀ n q, dist (Y (p (k n q))) (Y q) < (1/2:ℝ)^n := by
  classical
  let : SecondCountableTopology (range Y) := hY.isSeparable_range.secondCountableTopology
  let d := TopologicalSpace.denseSeq (range Y)
  let p (i : ℕ) := (d i).property.choose
  have cover (n : ℕ) (q : α) : ∃ i, dist (Y (p i)) (Y q) < (1/2:ℝ)^n := by
    obtain ⟨i,hi⟩ := (TopologicalSpace.denseRange_denseSeq (range Y)).exists_dist_lt
      ⟨Y q,q,rfl⟩ (show 0 < (1/2:ℝ)^n by positivity)
    refine ⟨i,?_⟩
    rw [dist_comm,show Y (p i) = (d i).val from (d i).property.choose_spec]
    exact hi
  refine ⟨p,fun n q => Nat.find (cover n q),fun n => ?_,fun n q => Nat.find_spec (cover n q)⟩
  apply measurable_find (cover n)
  exact fun i => measurableSet_lt (stronglyMeasurable_const.dist hY).measurable measurable_const

theorem measurable_site_values (W : WhiteNoise P F) (h : PredictableField F B) (s : ℝ≥0) :
    StronglyMeasurable (fun p : sites P B s => stochasticConvolution W h p.property) := by
  obtain ⟨X,hX⟩ := exists_version W h s
  let Y (p : sites P B s) := stochasticConvolution W h p.property
  have he (p : sites P B s) : X p.val =ᵐ[P] (Y p : Ω → ℝ) := hX.agrees _ _ _
  refine stronglyMeasurable_sections (f := fun p : sites P B s => X p.val)
    (hX.measurable.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))
    (fun p => (Lp.memLp (Y p)).ae_eq (he p).symm) Y ?_
  intro p q
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (Y p) (Y q),he p,he q] with ω hz hp hq
  rw [hz,Pi.sub_apply,hp,hq]
  simp [sq]

theorem at_site (W : WhiteNoise P F) (h : PredictableField F B) (p : sites P B s) :
    integralUpTo W (h.heatIntegrand s p.val.1 p.val.2) ((heatDomain_iff_memLp h).mp p.property)
      p.val.1 = stochasticConvolution W h p.property := by
  let hf := (heatDomain_iff_memLp h).mp p.property
  have he : timeWindow 0 p.val.1 (heatIntegrand B s p.val.1 p.val.2) =
      heatIntegrand B s p.val.1 p.val.2 := by
    funext t ω y
    by_cases ht : t ∈ Ioc 0 p.val.1
    · simp [timeWindow,ht]
    · have hn : ¬ (0 < t ∧ t < p.val.1) := fun hh => ht ⟨hh.1,hh.2.le⟩
      simp [timeWindow,ht,heatIntegrand,delayedConvolutionKernel,convolutionKernel,hn]
  unfold integralUpTo stochasticConvolution predictableIntegral
  apply congrArg (closureIntegral W)
  apply Subtype.ext
  apply MemLp.toLp_congr (timeWindow_memLp hf 0 p.val.1) hf
  rw [he]

/-- Select a countable family of terminal integrals and read their running
versions at the observation time. No continuity of the convolution in x
or pointwise moment hypothesis on B is used. -/
theorem predictable_sites (W : WhiteNoise P F) (h : PredictableField F B) (s T : ℝ≥0) :
    ∃ V : SolutionField Ω, PredictableField F V ∧
      ∀ p : sites P B s, p.val.1 ∈ Ioc 0 T →
        (stochasticConvolution W h p.property : Ω → ℝ) =ᵐ[P] fun ω => V p.val.1 ω p.val.2 := by
  classical
  cases isEmpty_or_nonempty (sites P B s) with
  | inl =>
    refine ⟨fun _ _ _ => 0,?_,fun p => isEmptyElim p⟩
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact measurable_const
  | inr =>
    obtain ⟨p,k,hk,hd⟩ := dictionary (measurable_site_values W h s)
    let f (u : sites P B s) := h.heatIntegrand s u.val.1 u.val.2
    let i (u : sites P B s) := (heatDomain_iff_memLp h).mp u.property
    choose Z hm he using fun j => past_integral W (f (p j)) (i (p j)) T
    let l (n : ℕ) (q : ℝ≥0 × ℝ) := if hq : q ∈ sites P B s then k n ⟨q,hq⟩ else 0
    have hl (n) : Measurable (l n) :=
      (hk n).dite (measurable_const (a := (0:ℕ))) (measurable_sites h s)
    refine ⟨fun q ω x => limsup (fun n => Z (l n (q,x)) q ω) atTop,?_,?_⟩
    · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
      apply Measurable.limsup
      intro n
      have hz : Measurable (fun z : (ℝ≥0 × Ω) × ℕ => Z z.2 z.1.1 z.1.2) :=
        measurable_from_prod_countable_left fun j => hm j
      exact hz.comp (measurable_fst.prodMk ((hl n).comp
        ((Picard.predictable_time.comp measurable_fst).prodMk measurable_snd)))
    intro q hq
    have el (n) : l n q.val = k n q := by simp [l,q.property]
    let V (n : ℕ) := integralUpTo W (f (p (k n q))) (i (p (k n q))) q.val.1
    apply scalar_limit (V := V) (f := fun n => Z (l n q.val) q.val.1)
    · apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ summable_geometric_two
      intro n
      rw [← dist_eq_norm,← at_site W h q]
      exact (past_dist W _ _ _ _ _).trans (hd n q).le
    intro n
    rw [el]
    exact he _ _ hq

theorem predictable_convolution (W : WhiteNoise P F) (h : PredictableField F B) (s T : ℝ≥0)
    (ha : 0 ≤ a) :
    ∃ V : SolutionField Ω, PredictableField F V ∧
      ∀ r ∈ Ioc s T, ∀ hi : FiniteInput P B s r a, Represents (convolution W h ha hi) (V r) := by
  obtain ⟨V,hV,hv⟩ := predictable_sites W h s T
  obtain ⟨X,hX⟩ := exists_version W h s
  let Y (p : ℝ≥0 × ℝ) (ω : Ω) := if p.1 ∈ Ioc s T then V p.1 ω p.2 else X p ω
  have hy : IsVersion W h s Y := by
    constructor
    · exact Measurable.ite (measurable_fst.fst measurableSet_Ioc)
        ((measurable_field hV).comp (measurable_fst.fst.prodMk
          (measurable_snd.prodMk measurable_fst.snd))) hX.measurable
    intro r x hd
    by_cases hr : r ∈ Ioc s T
    · simpa only [Y,ite_eq_left hr] using
        (hv ⟨(r,x),hd⟩ ⟨lt_of_le_of_lt bot_le hr.1,hr.2⟩).symm
    simpa only [Y,ite_eq_right hr] using hX.agrees r x hd
  refine ⟨V,hV,fun r hr hi => ?_⟩
  simpa only [Represents,Y,ite_eq_left hr] using (hy.convolution_rows ha hi).agrees

end SheTheorem.Linear
