module
public import SheTheorem.Linear.StoppedMesh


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


theorem integral_comparison {f : ℝ → ℝ} {B l : ℝ} (hl : 0 ≤ l)
    (hi : IntegrableOn f (Ioc 0 (T:ℝ)))
    (h : ∀ r ∈ Icc 0 (T:ℝ), f r ≤ B + l * ∫ q in Ioc 0 r, f q) :
    ∀ r ∈ Icc 0 (T:ℝ), f r ≤ exp (l*r) * B := by
  let g (q : ℝ) := exp (l*q)*B
  have hc : Continuous g := by unfold g; fun_prop
  have hd (q : ℝ) : HasDerivAt g (l*g q) q := by
    convert (((hasDerivAt_id' q).const_mul l).exp.mul_const B) using 1
    unfold g; ring
  have hj : IntegrableOn g (Ioc 0 (T:ℝ)) := hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let p := fun q => max (f q - g q) 0
  have hp : IntegrableOn p (Ioc 0 (T:ℝ)) := (hi.sub hj).pos_part
  have hn (q) : 0 ≤ p q := le_max_right _ _
  have hz : ∀ r ∈ Ioc 0 (T:ℝ), p r = 0 := by
    apply Ito.gronwall le_rfl hl hp hn
    intro r hr
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1.le
      hc.continuousOn (fun q _ => hd q) ((continuous_const.mul hc).intervalIntegrable 0 r)
    rw [intervalIntegral.integral_of_le hr.1.le,integral_const_mul,show g 0 = B by simp [g]] at he
    have sub : Ioc 0 r ⊆ Ioc 0 (T:ℝ) := Ioc_subset_Ioc_right hr.2
    apply max_le _ (mul_nonneg hl (integral_nonneg hn))
    have hm := integral_mono ((hi.mono_set sub).sub (hj.mono_set sub)) (hp.mono_set sub)
      (show (fun q => f q - g q) ≤ p from fun _ => le_max_left _ _)
    simp only [Pi.sub_apply] at hm
    rw [integral_sub (hi.mono_set sub) (hj.mono_set sub)] at hm
    have := mul_le_mul_of_nonneg_left hm hl
    linarith [h r (Ioc_subset_Icc_self hr)]
  intro r hr
  rcases hr.1.eq_or_lt with e|e
  · subst r; simpa using h 0 ⟨le_rfl,hr.2⟩
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq (hz r ⟨e,hr.2⟩))

theorem integrable_distance {X Y : State P a} {f g : Ω → ℝ → ℝ} (ha : 0 < a)
    (hx : Represents X f) (hy : Represents Y g) :
    Integrable (fun ω => weightedL1 a (f ω) (g ω)) P := by
  refine (mean_eq ha |X-Y|).1.congr ?_
  filter_upwards [hx,hy,Lp.coeFn_abs (X-Y),Lp.coeFn_sub X Y] with ω hu hv hw he
  rw [spatialMean_apply,hw,he,Pi.sub_apply,weightedL1,← spatial_integral a (fun x => |f ω x - g ω x|)]
  apply integral_congr_ae
  filter_upwards [hu,hv,Lp.coeFn_abs (X ω-Y ω),Lp.coeFn_sub (X ω) (Y ω)] with x hu hv hw he
  rw [hw,he,Pi.sub_apply,hu,hv]

namespace Stopped
variable (U V : Stopped W b σ τ T κ n)

theorem stability (H : HorizonBounds b σ γ T C L K d m₀) (hg : γ ∈ Icc (3/4:ℝ) 1)
    (hw : 8*((d:ℝ)+(max (m₀:ℝ) 1)*κ.val) + 2*κ.val < a) (ht : t ≤ T) :
    Integrable (fun ω => weightedL1 a (U.U t ω) (V.U t ω)) P ∧
      (∫ ω, weightedL1 a (U.U t ω) (V.U t ω) ∂P) ≤
        exp ((a^2/2 + L)*t) * weightedL1 a U.f V.f := by
  have hk : 2*κ.val < a := lt_of_le_of_lt (le_add_of_nonneg_left (by have := κ.property; positivity)) hw
  have ha : 0 < a := lt_trans (by have := κ.property; positivity) hk
  refine ⟨integrable_distance ha (U.reprX ha hk ht) (V.reprX ha hk ht),?_⟩
  have h : ∀ r ∈ Icc 0 (T:ℝ), U.gap V ha hk r ≤ weightedL1 a U.f V.f +
      L * ∫ q in Ioc (0:ℝ) r, U.gap V ha hk q := by
    intro r hr
    simpa only [Real.coe_toNNReal _ hr.1] using U.integral_gap V ha hk H hg hw
      (t := r.toNNReal) (Real.toNNReal_le_iff_le_coe.mpr hr.2)
  have he := integral_comparison L.property (U.gap_integrable V ha hk 0 T) h t ⟨t.property,ht⟩
  rw [gap,Real.toNNReal_coe,expectedL1_sub (U.reprX ha hk ht) (V.reprX ha hk ht),
    exp_neg,inv_mul_le_iff₀ (exp_pos _),← mul_assoc,← exp_add,← add_mul] at he
  exact he

end Stopped
end SheTheorem.Linear
