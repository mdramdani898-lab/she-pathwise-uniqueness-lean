module
public import SheTheorem.WeakExistence.ForwardEquation

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw.Forward
open Picard WeightedConvolution HilbertIntegral
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {Y : Ω → FieldPath}
    {b σ : Coefficient} {f : CTem} {T r : ℝ≥0} {M : ℝ} {G B : SolutionField Ω}

open Moments

theorem envelope_of_ten (hu : PredictableField F (readPath Y)) (hb : Measurable b)
    (hs : Measurable σ) (hc : ConditionH b σ)
    (ht : TenBound P T 0 1 M (readPath Y)) :
    ∃ L, RestartEnvelope P (applyField b (readPath Y)) (applyField σ (readPath Y)) T L 1 := by
  obtain ⟨_,_,hh⟩ := hc
  obtain ⟨C,_,_,_,_,hk⟩ := hh T
  refine ⟨C*(1+M)+C*(1+M),fun q hq x => ?_⟩
  let u (ω : Ω) := Y ω q x
  let p : Site T := (⟨q,hq⟩,x)
  have hr : MemLp u 10 P := (ht p).1
  have he : lpNorm u 10 P ≤ M * exp (1*|x|) := by
    have eq := (ht p).2
    change exp (-0 * q / 2 - 1 * |x|) * lpNorm u 10 P ≤ M at eq
    rw [neg_zero,zero_mul,zero_div,zero_sub,exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)] at eq
    exact eq
  let A (ω : Ω) := 1 + ‖u ω‖
  have ha : MemLp A 10 P := (memLp_const _).add hr.norm
  have hl : lpNorm A 10 P ≤ 1 + lpNorm u 10 P := by
    have e := lpNorm_add_le (g:=fun ω => ‖u ω‖) (memLp_const (μ:=P) (p:=10) (1:ℝ)) (by norm_num)
    rw [norm_probability,abs_one,← toReal_eLpNorm,
      ← toReal_eLpNorm (f:=fun ω => ‖u ω‖),eLpNorm_norm u hr.aestronglyMeasurable] at e
    simp only [toReal_eLpNorm] at e
    exact e
  have aux (a : Coefficient) (ma : Measurable a)
      (h : ∀ z, |a (q,x,z)| ≤ C * (1+|z|)) :
      ∃ hv : MemLp (fun ω => a (q,x,u ω)) 2 P, ‖hv.toLp _‖ ≤ C*(1+M) * exp (1*|x|) := by
    have hm : Measurable (fun ω => a (q,x,u ω)) :=
      (measurable_field (predictable_apply ma hu)).comp
        (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    have hab (ω) : ‖a (q,x,u ω)‖ ≤ (C:ℝ) * A ω := h _
    have hv := (ha.const_mul (C:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ hab)
    have hn := lpNorm_mono_real (ha.const_mul (C:ℝ)) hab
    rw [norm_scale,abs_of_nonneg C.coe_nonneg] at hn
    have hx : (2:ℝ≥0∞) ≤ 10 := by norm_num
    refine ⟨hv.mono_exponent hx,?_⟩
    rw [Lp.norm_toLp]
    refine (ENNReal.toReal_mono hv.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le hx)).trans (hn.trans ?_)
    rw [mul_assoc,add_mul,one_mul]
    exact mul_le_mul_of_nonneg_left (hl.trans
      (add_le_add (one_le_exp_iff.mpr (by positivity)) he)) C.coe_nonneg
  obtain ⟨hg,hg'⟩ := aux b hb fun z =>
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hk.growth _ hq x z)
  obtain ⟨hn,hn'⟩ := aux σ hs fun z =>
    (le_add_of_nonneg_left (abs_nonneg _)).trans (hk.growth _ hq x z)
  exact ⟨hg,hn,by rw [add_mul]; exact add_le_add hg' hn'⟩

end SheTheorem.JointLaw.Forward

namespace SheTheorem.JointLaw
open Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {b σ : Coefficient} {f : CTem}
    {φ : StateMollifier} {γ : ℝ}

theorem Coupling.source_window (c : Coupling W b σ φ f) (h : ConditionHAt b σ γ)
    (hb : Measurable b) (hs : Measurable σ) (n : ℕ) (ψ : SmoothTest) (T : ℝ≥0) :
    (residual b f ψ T ∘ c.source (c.index n)) =ᵐ[P]
      (predictableIntegral W
        (((c.copy n).src.testedDiffusion (measurable_regularizeState φ hs _) ψ).timeWindow 0 T)
        (c.source_mem h hs n ψ T) : Ω → ℝ) := by
  have hc := condition_regularized h hs φ (Nat.succ_pos (c.k n))
  have hm := measurable_regularizeState φ hs (c.index n)
  obtain ⟨_,_,ht⟩ := (c.family T).bounds ⟨1,one_pos⟩
  obtain ⟨_,he⟩ := Forward.envelope_of_ten (c.copy n).src hb hm hc (ht _ (Nat.succ_pos _)).1
  exact Forward.window (c.copy n).src hb hm hc ((c.family T).equation _ (Nat.succ_pos _))
    he ψ (c.source_mem h hs n ψ T)

variable [F.IsRightContinuous] [F.IsComplete P]

theorem Coupling.weak (c : Coupling W b σ φ f) (h : ConditionHAt b σ γ)
    (hb : Measurable b) (hs : Measurable σ) :
    WeakSolution c.noise b σ f (readPath c.target) :=
  c.weak_of_source_window h hb hs (c.source_window h hb hs)

/-- The weak existence construction retains its full noise code and deterministic
decoder. These witnesses allow a change of probability space without assuming
that equal marginal laws suffice for transferring stochastic integrals. -/
theorem weak_existence_coded (W : WhiteNoise P F) (hB : BorelCoefficients b σ)
    (h : ConditionH b σ) (f : CTem) :
    ∃ (X : Sample → State) (hx : Measurable X) (U : WhiteNoise sample (usual sample hx)),
      SameNoise W sample (fun u => (X u).2) ∧ Compatible sample X ∧
      (∀ A u, U.value A u = decode W A (X u).2) ∧
      WeakSolution U b σ f (readPath (fun u => (X u).1)) := by
  obtain ⟨γ,hc⟩ := h
  obtain ⟨Y,k,V,B,hv,hx,hf,hk,_,ht,_,hi,ha,hp,R,N,_,_,hl,hn,h0,hd,he,_⟩ :=
    coupled_noise_decoded W hc hB.1 hB.2 StateMollifier.standard f
  let c : Coupling W b σ StateMollifier.standard f :=
    ⟨Y,k,V,B,hv,hx,hf,hk,ht,hp,R,N,fun n =>
      ⟨(hf 0).predictable _ (Nat.succ_pos _),ha n,fun A => (hl n A).symm⟩,hn,h0⟩
  exact ⟨B,hx,N,hd,hi,he,c.weak hc hB.1 hB.2⟩

/-- From a given admissible driving noise, construct a weak solution on
a completed probability space with a reconstructed compatible white noise.
The source and output filtrations can be different. -/
theorem weak_existence (W : WhiteNoise P F) (hB : BorelCoefficients b σ) (h : ConditionH b σ)
    (f : CTem) :
    ∃ G : Filtration ℝ≥0 (inferInstance : MeasurableSpace Sample),
      ∃ (_hr : G.IsRightContinuous) (_hc : G.IsComplete sample),
      ∃ N : WhiteNoise sample G, ∃ u : SolutionField Sample, WeakSolution N b σ f u := by
  obtain ⟨X,hx,N,_,_,_,hw⟩ := weak_existence_coded W hB h f
  exact ⟨usual sample hx,inferInstance,inferInstance,N,readPath (fun u => (X u).1),hw⟩

end SheTheorem.JointLaw
