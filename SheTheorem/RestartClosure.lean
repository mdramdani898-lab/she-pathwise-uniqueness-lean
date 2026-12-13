module
public import SheTheorem.RestartDrift
public import SheTheorem.WalshWindowOperator

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.WeightedConvolution
open HilbertIntegral
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {a κ M : ℝ}
    {F : Filtration ℝ≥0 m} {G B U : SolutionField Ω} {s r T : ℝ≥0}

/-- A random weighted L² class representing a given spatial function
almost surely. The exceptional spatial set may depend on the sample. -/
def Represents (Z : State P a) (u : Ω → ℝ → ℝ) : Prop :=
  ∀ᵐ ω ∂P, (Z ω : ℝ → ℝ) =ᵐ[spatialMeasure a] u ω

/-- Only countably many spatial restrictions are needed at each time. -/
def LocallyEqual (P : Measure Ω) (u v : Ω → ℝ → ℝ) : Prop :=
  ∀ n : ℕ, ∀ᵐ ω ∂P, u ω =ᵐ[volume.restrict (Icc (-(n:ℝ)) n)] v ω

variable {X Y : State P a} {u v : Ω → ℝ → ℝ}

theorem LocallyEqual.exhaust (h : LocallyEqual P u v) :
    ∀ᵐ ω ∂P, u ω =ᵐ[volume] v ω := by
  filter_upwards [ae_all_iff.mpr h] with ω hw
  have hn (n : ℕ) : ∀ᵐ x ∂volume, x ∈ Icc (-(n:ℝ)) n → u ω x = v ω x :=
    (ae_restrict_iff' measurableSet_Icc).mp (hw n)
  filter_upwards [ae_all_iff.mpr hn] with x hx
  obtain ⟨n,hn'⟩ := exists_nat_gt |x|
  exact hx n (abs_le.mp hn'.le)

theorem Represents.of_local (hx : Represents X v) (h : LocallyEqual P u v) :
    Represents X u := by
  filter_upwards [hx,h.exhaust] with ω hw hω
  exact hw.trans ((withDensity_absolutelyContinuous volume _).ae_eq hω.symm)

theorem Represents.unique (hx : Represents X u) (hy : Represents Y u) : X = Y := by
  apply Lp.ext
  filter_upwards [hx,hy] with ω hw hv
  exact Lp.ext (hw.trans hv.symm)

theorem Represents.add (hx : Represents X u) (hy : Represents Y v) :
    Represents (X+Y) (fun ω x => u ω x + v ω x) := by
  filter_upwards [hx,hy,Lp.coeFn_add X Y] with ω hw hv he
  rw [he,Pi.add_apply]
  exact (Lp.coeFn_add (X ω) (Y ω)).trans (hw.add hv)

theorem Represents.evolve (hx : Represents X u) (ha : 0 ≤ a) (t : ℝ≥0) :
    Represents (evolve P ha t X) (fun ω => heatAverage (u ω) t) := by
  filter_upwards [hx,(heatOp ha t.property).coeFn_compLpL X] with ω hw he
  unfold WeightedConvolution.evolve
  rw [he]
  exact heatOp_row ha _ _ hw

variable [IsProbabilityMeasure P] {W : WhiteNoise P F} {hb : PredictableField F B}
    {f : CTem}

theorem represents_initial (P : Measure Ω) [IsProbabilityMeasure P] (ha : 0 < a)
    (f : CTem) (r : ℝ≥0) :
    Represents (evolve P ha.le r (Lp.const 2 P (initialClass ha f)))
      (fun _ => heatAverage f r) := by
  apply Represents.evolve (u := fun _ => f)
  filter_upwards [Lp.coeFn_const 2 P (initialClass ha f)] with ω hw
  rw [hw]
  exact (ctem_mem ha f).coeFn_toLp

/-- The local mild equation at one deterministic time. The scalar convolution
can use any jointly measurable Walsh version. No event uniform in time occurs. -/
def LocalMildAt (W : WhiteNoise P F) (hb : PredictableField F B)
    (f : CTem) (G U : SolutionField Ω) (r : ℝ≥0) : Prop :=
  ∃ V, IsVersion W hb 0 V ∧ LocallyEqual P (U r)
    (fun ω x => heatAverage f r x + pointDrift G 0 r ω x + V (r,x) ω)

/-- It suffices to have a scalar Walsh representative at this time alone,
with the identity for Lebesgue-almost every output point. -/
theorem LocalMildAt.of_fixed {v : Ω → ℝ → ℝ} (hm : Measurable (Function.uncurry v))
    (hv : ∀ᵐ x ∂volume, ∃ hd : HeatDomain P B 0 r x,
      (fun ω => v ω x) =ᵐ[P] (stochasticConvolution W hb hd : Ω → ℝ))
    (he : LocallyEqual P (U r)
      (fun ω x => heatAverage f r x + pointDrift G 0 r ω x + v ω x)) :
    LocalMildAt W hb f G U r := by
  obtain ⟨V,hV⟩ := exists_version W hb 0
  have h : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume, v ω x = V (r,x) ω := by
    apply (Measure.ae_ae_comm (p := fun ω x => v ω x = V (r,x) ω)
      (measurableSet_eq_fun hm (hV.output_measurable r))).mpr
    filter_upwards [hv] with x hx
    obtain ⟨hd,hx'⟩ := hx
    exact hx'.trans (hV.agrees r x hd).symm
  refine ⟨V,hV,fun n => ?_⟩
  filter_upwards [he n,h] with ω hw hvw
  refine hw.trans ?_
  filter_upwards [ae_restrict_of_ae hvw] with x hxx
  rw [hxx]

def originalState (W : WhiteNoise P F) (hg : PredictableField F G)
    (hb : PredictableField F B) (f : CTem) (h : RestartEnvelope P G B T M κ)
    (ha : 0 < a) (hk : 2*κ < a) (hr : r ≤ T) : State P a :=
  evolve P ha.le r (Lp.const 2 P (initialClass ha f)) +
    drift ha.le (h.second.1.state hg ha hk) 0 r +
    convolution W hb ha.le (h.second.2.input hb ha.le hk bot_le hr)

theorem LocalMildAt.represents (hu : LocalMildAt W hb f G U r) (hg : PredictableField F G)
    (h : RestartEnvelope P G B T M κ) (ha : 0 < a) (hk : 2*κ < a) (hr : r ≤ T) :
    Represents (originalState W hg hb f h ha hk hr) (U r) := by
  obtain ⟨V,hV,he⟩ := hu
  have hd : Represents (drift ha.le (h.second.1.state hg ha hk) 0 r) (pointDrift G 0 r) :=
    (h.second.1.drift_rows hg ha hk 0 hr).2.agrees
  have hn : Represents (convolution W hb ha.le (h.second.2.input hb ha.le hk bot_le hr))
      (fun ω x => V (r,x) ω) :=
    (hV.convolution_rows ha.le (h.second.2.input hb ha.le hk bot_le hr)).agrees
  exact (((represents_initial P ha f r).add hd).add hn).of_local he

/-- Lemma 2.7. The hypotheses on the local identity are used at s and r
only. The conclusion is in L²(P;L²(ρ dx)), including s = 0 and s = r. -/
theorem restart_of_local (W : WhiteNoise P F) (hg : PredictableField F G)
    (hb : PredictableField F B) (f : CTem) (h : RestartEnvelope P G B T M κ)
    (hκ : 0 ≤ κ) (hk : 2*κ < a) (hs : s ≤ r) (hr : r ≤ T)
    (hu : ∀ t ≤ T, LocalMildAt W hb f G U t) :
    let ha : 0 < a := lt_of_le_of_lt (mul_nonneg (by norm_num) hκ) hk
    ∃ X Y : State P a, Represents X (U s) ∧ Represents Y (U r) ∧
      Y = evolve P ha.le (r-s) X + drift ha.le (h.second.1.state hg ha hk) s r +
        convolution W hb ha.le (h.second.2.input hb ha.le hk hs hr) := by
  intro ha
  refine ⟨_,_,(hu s (hs.trans hr)).represents hg h ha hk (hs.trans hr),
    (hu r hr).represents hg h ha hk hr,?_⟩
  exact mild_restart W hb ha f (h.second.1.state hg ha hk) hs
    (h.second.1.drift_integrable hg ha hk 0 s) (h.second.1.drift_integrable hg ha hk 0 r)
    (h.second.2.input hb ha.le hk bot_le (hs.trans hr))
    (h.second.2.input hb ha.le hk bot_le hr) rfl rfl

/-- The same restart returned to scalar spatial representatives. -/
theorem restart_spatial (W : WhiteNoise P F) (hg : PredictableField F G)
    (hb : PredictableField F B) (f : CTem) (h : RestartEnvelope P G B T M κ)
    (hκ : 0 ≤ κ) (hk : 2*κ < a) (hs : s ≤ r) (hr : r ≤ T)
    (hu : ∀ t ≤ T, LocalMildAt W hb f G U t)
    {V : (ℝ≥0 × ℝ) → Ω → ℝ} (hv : IsVersion W hb s V) :
    ∀ᵐ ω ∂P, U r ω =ᵐ[volume]
      (fun x => heatAverage (U s ω) (r-s : ℝ≥0) x + pointDrift G s r ω x + V (r,x) ω) := by
  have ha : 0 < a := lt_of_le_of_lt (mul_nonneg (by norm_num) hκ) hk
  obtain ⟨X,Y,hX,hY,he⟩ := restart_of_local W hg hb f h hκ hk hs hr hu
  have hd : Represents (drift ha.le (h.second.1.state hg ha hk) s r) (pointDrift G s r) :=
    (h.second.1.drift_rows hg ha hk s hr).2.agrees
  have hn : Represents (convolution W hb ha.le (h.second.2.input hb ha.le hk hs hr))
      (fun ω x => V (r,x) ω) :=
    (hv.convolution_rows ha.le (h.second.2.input hb ha.le hk hs hr)).agrees
  rw [he] at hY
  filter_upwards [hY,((hX.evolve ha.le (r-s)).add hd).add hn] with ω h₁ h₂
  exact (volume_ac a).ae_eq (h₁.symm.trans h₂)

end SheTheorem.WeightedConvolution
