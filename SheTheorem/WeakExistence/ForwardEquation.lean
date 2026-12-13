module
public import SheTheorem.WeakExistence.ForwardMild

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw.Forward
open Picard WeightedConvolution HilbertIntegral
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {Y : Ω → FieldPath}
    {b σ : Coefficient} {f : CTem} {T r : ℝ≥0} {M : ℝ} {G B : SolutionField Ω}

theorem versions (hu : PredictableField F (readPath Y)) (hb : Measurable b)
    (hp : PredictableField F (applyField σ (readPath Y))) (hc : ConditionH b σ)
    (hm : FieldMild b σ W f T (readPath Y))
    (h : RestartEnvelope P (applyField b (readPath Y)) (applyField σ (readPath Y)) T M 1) :
    Versions W hp h.second.2 (remainder Y b f) := by
  let G := applyField b (readPath Y)
  have hg := predictable_apply hb hu
  have ha : (0:ℝ) < 3 := by norm_num
  have hk : (2:ℝ)*1 < 3 := by norm_num
  intro ψ r hr
  have hu' := (local_mild hu hb hp hm hr).represents hg h ha hk hr
  let X := evolve P ha.le r (Lp.const 2 P (initialClass ha f))
  let L := WeightedConvolution.drift ha.le (h.second.1.state hg ha hk) 0 r
  let N := convolution W hp ha.le (h.second.2.input hp ha.le hk bot_le hr)
  have test := convolution_test W hp ha.le (h.second.2.input hp ha.le hk bot_le hr)
    ψ (source_mem hp h.second.2 ψ hr)
  rw [source_up W hp] at test
  filter_upwards [hu',represents_initial P ha f r,
    (h.second.1.drift_rows hg ha hk 0 hr).2.agrees,test,
    Lp.coeFn_add X L,Lp.coeFn_add (X+L) N] with ω hy hx hl hn he he'
  have eq := test_inner ψ _ hy
  change inner ℝ (testVector 3 ψ) ((X+L+N) ω) = spacePair (Y ω r) ψ.val at eq
  have h₁ : inner ℝ (testVector 3 ψ) (X ω) = spacePair (CTem.heat r f) ψ.val :=
    test_inner ψ _ hx
  have h₂ : inner ℝ (testVector 3 ψ) (L ω) = D G ψ r ω := by
    obtain ⟨C,hC⟩ := path_growth hc Y T ω
    exact (test_inner ψ _ hl).trans
      ((Backward.drift_pair (κ:=⟨1,one_pos⟩) ψ hg ω
        (fun q hq => hC q (hq.trans hr))).trans (drift_eval (drift_env hg ω hC) hr ψ).symm)
  rw [he',Pi.add_apply,he,Pi.add_apply,inner_add_right,inner_add_right,h₁,h₂] at eq
  change inner ℝ (testVector 3 ψ) (N ω) = _ at hn
  change spacePair (Y ω r) ψ.val - (spacePair (CTem.heat r f) ψ.val + D G ψ r ω) = _
  rw [← eq,add_sub_cancel_left,hn]

theorem window (hu : PredictableField F (readPath Y)) (hb : Measurable b) (hs : Measurable σ)
    (hc : ConditionH b σ) (hm : FieldMild b σ W f T (readPath Y))
    (h : RestartEnvelope P (applyField b (readPath Y)) (applyField σ (readPath Y)) T M 1)
    (ψ : SmoothTest)
    (hf : MemLp (zeroExtendField (timeWindow 0 T (testedDiffusion σ (readPath Y) ψ))) 2
      (noiseMeasure P)) :
    (residual b f ψ T ∘ Y) =ᵐ[P]
      (predictableIntegral W ((hu.testedDiffusion hs ψ).timeWindow 0 T) hf : Ω → ℝ) := by
  have hp := predictable_apply hs hu
  have hj := versions hu hb hp hc hm h
  have hn := noise_formula W hp h.second.2 hj ψ (remainder_meas hu hb f ψ.dx.dx)
    (hu.testedDiffusion hs ψ) hf
  have ht := f.heat_weak_interval ψ (d:=0) (r:=(T:ℝ)) T.property
  simp only [sub_zero,Real.toNNReal_coe] at ht
  filter_upwards [hn] with ω hw
  obtain ⟨C,hC⟩ := path_growth hc Y T ω
  let G := applyField b (readPath Y)
  obtain ⟨hd,hg,he⟩ := drift_formula (drift_env (predictable_apply hb hu) ω hC) ψ
  let U (q : ℝ) := (1/2:ℝ) * spacePair (CTem.heat q.toNNReal f) ψ.second
  let V (q : ℝ) := D G ψ.dx.dx q.toNNReal ω
  let Z (q : ℝ) := remainder Y b f ψ.dx.dx q.toNNReal ω
  let A (q : ℝ) := spacePair (G q.toNNReal ω) ψ.val
  let I := Ioc (0:ℝ) T
  have hU : IntegrableOn U I := ht.1
  have hV : IntegrableOn V I := hd
  have hZ : IntegrableOn Z I := hw.1
  have hA : IntegrableOn A I := hg
  have de : driftIntegral b (readPath Y) ψ ω T =
      (∫ q in I, U q) + (1/2:ℝ) * (∫ q in I, V q) +
        (1/2:ℝ) * (∫ q in I, Z q) + ∫ q in I, A q := by
    have hUV : IntegrableOn (fun q => U q + 1/2 * V q) I := hU.add (hV.const_mul _)
    have hUVZ : IntegrableOn (fun q => U q + 1/2 * V q + 1/2 * Z q) I :=
      hUV.add (hZ.const_mul _)
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_add hU (hV.const_mul _),← integral_add hUV (hZ.const_mul _),
      ← integral_add hUVZ hA]
    apply integral_congr_ae
    filter_upwards [] with q
    change (1/2:ℝ) * spacePair (Y ω q.toNNReal) ψ.dx.dx.val + A q =
      (1/2:ℝ) * spacePair (CTem.heat q.toNNReal f) ψ.dx.dx.val + (1/2:ℝ)*V q +
        (1/2:ℝ)*(spacePair (Y ω q.toNNReal) ψ.dx.dx.val -
          (spacePair (CTem.heat q.toNNReal f) ψ.dx.dx.val + V q)) + A q
    ring
  have eq₁ : spacePair (CTem.heat T f) ψ.val - spacePair f ψ.val = ∫ q in I, U q := ht.2
  have eq₂ : D G ψ T ω - (∫ q in I, A q) = (1/2:ℝ)*(∫ q in I, V q) := he
  change spacePair (Y ω T) ψ.val - (spacePair f ψ.val + driftIntegral b (readPath Y) ψ ω T) = _
  refine Eq.trans ?_ hw.2
  rw [de,← eq₁,← eq₂]
  change _ = spacePair (Y ω T) ψ.val -
    (spacePair (CTem.heat T f) ψ.val + D G ψ T ω) - (1/2:ℝ) * (∫ q in I, Z q)
  ring

end SheTheorem.JointLaw.Forward
