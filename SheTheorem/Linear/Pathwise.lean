module
public import SheTheorem.Linear.CommonStop
public import SheTheorem.Linear.StoppedStability


@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear
open WeightedConvolution

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}
    {τ : Ω → WithTop ℝ≥0} {T s t r : ℝ≥0} {b σ : Coefficient} {κ : PositiveExponent}
    {n a γ : ℝ} {C L K d m₀ : ℝ≥0}


namespace Localization

theorem choose_exponent (ha : 8*(d:ℝ) < a) (m₀ : ℝ≥0) :
    ∃ κ : PositiveExponent, 8*((d:ℝ)+(max (m₀:ℝ) 1)*κ.val) + 2*κ.val < a := by
  let k := 8 * max (m₀:ℝ) 1 + 2
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨z,hz,h⟩ := exists_between (div_pos (sub_pos.mpr ha) hk)
  refine ⟨⟨z,hz⟩,?_⟩
  have := (lt_div_iff₀ hk).mp h
  unfold k at this
  dsimp
  linarith

omit [IsProbabilityMeasure P] in
theorem remove_stop (X : ℕ → Ω → ℝ) (Y : Ω → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ i ω, 0 ≤ X i ω) (hy : ∀ ω, 0 ≤ Y ω)
    (hev : ∀ᵐ ω ∂P, ∀ᶠ i in atTop, X i ω = Y ω)
    (hi : ∀ i, Integrable (X i) P ∧ (∫ ω, X i ω ∂P) ≤ B) :
    Integrable Y P ∧ (∫ ω, Y ω ∂P) ≤ B := by
  have ht : ∀ᵐ ω ∂P, Tendsto (fun i => X i ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [hev] with ω hw
    exact tendsto_const_nhds.congr' (EventuallyEq.symm hw)
  let A (i : ℕ) (ω : Ω) := ENNReal.ofReal (X i ω)
  have he : (fun ω => ENNReal.ofReal (Y ω)) =ᵐ[P]
      fun ω => liminf (fun i => A i ω) atTop := by
    filter_upwards [hev] with ω hw
    symm
    apply Tendsto.liminf_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [hw] with i h
    simp only [A,h]
  have hl : (∫⁻ ω, ENNReal.ofReal (Y ω) ∂P) ≤ ENNReal.ofReal B := by
    rw [lintegral_congr_ae he]
    refine (lintegral_liminf_le' (f := A) (fun i => (hi i).1.aemeasurable.ennreal_ofReal)).trans ?_
    refine liminf_le_of_le (h := ?_)
    intro b h
    obtain ⟨i,hb⟩ := h.exists
    exact hb.trans ((ofReal_integral_eq_lintegral_ofReal (hi i).1
      (Eventually.of_forall (hx i))).symm.le.trans (ENNReal.ofReal_le_ofReal (hi i).2))
  have hn : 0 ≤ᵐ[P] Y := Eventually.of_forall hy
  have hY : Integrable Y P :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun i => (hi i).1.1) ht,
      (hasFiniteIntegral_iff_ofReal hn).mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hY,(ENNReal.ofReal_le_ofReal_iff hB).mp
    ((ofReal_integral_eq_lintegral_ofReal hY hn).le.trans hl)⟩

end Localization

open SheTheorem.Linear.Localization
variable {u v : SolutionField Ω} {f g : CTem}

/-- Proposition 2.1, equation (2). Here d is the spatial growth exponent
from (H), and a is the weight parameter λ. No moments of u or v are assumed. -/
theorem proposition_2_1 (hb : BorelCoefficients b σ) (hH : ConditionH b σ)
    (hu : WeakSolution W b σ f u) (hv : WeakSolution W b σ g v)
    (H : HorizonBounds b σ γ T C L K d m₀) (hg : γ ∈ Icc (3/4:ℝ) 1)
    (ha : 8*(d:ℝ) < a) (ht : t ≤ T) :
    Integrable (fun ω => weightedL1 a (u t ω) (v t ω)) P ∧
      (∫ ω, weightedL1 a (u t ω) (v t ω) ∂P) ≤
        exp ((a^2/2 + L)*t) * weightedL1 a f g := by
  obtain ⟨κ,hw⟩ := choose_exponent ha m₀
  obtain ⟨τ,hev,hτ⟩ := common hu hv κ T
  let X (i : ℕ) (ω : Ω) :=
    weightedL1 a (heatContinuation (τ i) u t ω) (heatContinuation (τ i) v t ω)
  refine remove_stop X _ (mul_nonneg (exp_pos _).le (weightedL1_nonneg ..))
    (fun _ _ => weightedL1_nonneg ..) (fun _ => weightedL1_nonneg ..) ?_ ?_
  · filter_upwards [hev] with ω hω
    filter_upwards [hω] with i hi
    have hs : (t : WithTop ℝ≥0) ≤ τ i ω := hi ▸ WithTop.coe_le_coe.mpr ht
    unfold X
    rw [heatContinuation_before _ hs,heatContinuation_before _ hs]
  intro i
  obtain ⟨hs,he,h₁,h₂⟩ := hτ i
  let U : Stopped W b σ (τ i) T κ (level f g κ i) := ⟨f,u,hu,hb,hH,hs,he,h₁⟩
  let V : Stopped W b σ (τ i) T κ (level f g κ i) := ⟨g,v,hv,hb,hH,hs,he,h₂⟩
  exact U.stability V H hg hw ht

end SheTheorem.Linear

namespace SheTheorem
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}
    {b σ : Coefficient}

/-- Pathwise uniqueness in Theorem 1.2, for every deterministic initial
condition, including the endpoint γ = 3/4. Each rational time may use its
own horizon, exponent in the weight and exceptional set. -/
theorem pathwise_unique (W : WhiteNoise P F) (hb : BorelCoefficients b σ)
    (hH : ConditionH b σ) (f : CTem) : PathwiseUnique W b σ f := by
  intro u v hu hv
  apply hu.paths.agree_of_dense_times hv.paths _ denseRange_ratTime
  intro i
  obtain ⟨γ,hg,h⟩ := hH
  obtain ⟨C,L,K,d,m₀,H⟩ := h ((i:ℝ).toNNReal)
  let a := 8*(d:ℝ)+1
  have ha : 8*(d:ℝ) < a := lt_add_one _
  obtain ⟨hi,he⟩ := Linear.proposition_2_1 hb ⟨γ,hg,h⟩ hu hv H hg ha le_rfl
  have ha' : 0 < a := by unfold a; positivity
  rw [(CTem.weightedL1_eq_zero_iff ha' f f).mpr rfl,mul_zero] at he
  have hn (ω : Ω) := weightedL1_nonneg a (u ((i:ℝ).toNNReal) ω) (v ((i:ℝ).toNNReal) ω)
  have hz := (integral_eq_zero_iff_of_nonneg hn hi).mp
    (le_antisymm he (integral_nonneg hn))
  filter_upwards [hu.paths,hv.paths,hz] with ω h₁ h₂ hw
  obtain ⟨p,_,hp⟩ := h₁
  obtain ⟨q,_,hq⟩ := h₂
  change weightedL1 a (u ((i:ℝ).toNNReal) ω) (v ((i:ℝ).toNNReal) ω) = 0 at hw
  rw [funext (hp _),funext (hq _)] at hw ⊢
  rw [(CTem.weightedL1_eq_zero_iff ha' _ _).mp hw]

end SheTheorem
