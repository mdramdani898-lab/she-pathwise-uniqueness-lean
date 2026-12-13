module
public import SheTheorem.Linear.ResidualEnergy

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

namespace Stopped

theorem enlarge (H : HorizonBounds b σ γ T C L K d m₀) :
    HorizonBounds b σ γ T C L (max K (2*C)) d (max m₀ 1) := by
  refine ⟨H.growth,H.drift,?_⟩
  intro q hq x z w hw
  refine (H.diffusion q hq x z w hw).trans ?_
  have hb : 1 ≤ 1 + |z| + |w| := by linarith [abs_nonneg z,abs_nonneg w]
  gcongr <;> simp

def J (K d m₀ : ℝ≥0) (κ : PositiveExponent) (n x : ℝ) :=
  (K:ℝ) * (1+2*n)^(m₀:ℝ) * exp ((d + (m₀:ℝ)*κ.val)*|x|)

def cap (C : ℝ≥0) (κ : PositiveExponent) (n x : ℝ) :=
  max 1 (2*(C:ℝ)*(1+n)) * exp (κ.val*|x|)

theorem cap_one (C : ℝ≥0) (κ : PositiveExponent) (n x : ℝ) : 1 ≤ cap C κ n x :=
  one_le_mul_of_one_le_of_one_le (le_max_left _ _)
    (one_le_exp_iff.mpr (mul_nonneg κ.property.le (abs_nonneg _)))

theorem residual_integrable (ha : 0 < a)
    (hw : 8*((d:ℝ)+(m₀:ℝ)*κ.val) + 2*κ.val < a) :
    Integrable (fun x => (16 * J K d m₀ κ n x^4 * cap C κ n x)^2) (spatialMeasure a) := by
  let A := (K:ℝ) * (1+2*n)^(m₀:ℝ)
  let B := max 1 (2*(C:ℝ)*(1+n))
  let k := (d:ℝ) + (m₀:ℝ)*κ.val
  refine (integrable_majorant (M := 16*A^4*B) (κ := 4*k+κ.val) ha.le
    (by unfold k; linarith)).congr ?_
  filter_upwards [] with x
  change (16*A^4*B)^2 * exp (2*(4*k+κ.val)*|x|) =
    (16 * (A*exp (k*|x|))^4 * (B*exp (κ.val*|x|)))^2
  rw [show 2*(4*k+κ.val)*|x| = 2*(4*(k*|x|)+κ.val*|x|) by ring,
    two_mul,exp_add,exp_add,show exp (4*(k*|x|)) = exp (k*|x|)^4 by
      simpa using Real.exp_nat_mul (k*|x|) 4]
  ring

theorem coeff_bound (hg : 0 ≤ γ) (H : HorizonBounds b σ γ T C L K d m₀) (hK : 2*C ≤ K) (hm : 1 ≤ m₀)
    (hn : 0 ≤ n) {q : ℝ≥0} (hq : q ≤ T) {x z w : ℝ}
    (hz : temWeight κ x * |z| ≤ n) (hw : temWeight κ x * |w| ≤ n) :
    let A := |σ (q,x,z) - σ (q,x,w)|
    A ≤ cap C κ n x ∧ A ≤ J K d m₀ κ n x * |z-w|^γ := by
  intro A
  let E := exp (κ.val*|x|)
  have he : 1 ≤ E := one_le_exp_iff.mpr (mul_nonneg κ.property.le (abs_nonneg _))
  have he' : 0 < E := exp_pos _
  rw [temWeight,neg_mul,exp_neg,inv_mul_eq_div,div_le_iff₀ he'] at hz hw
  have hgr : A ≤ 2*(C:ℝ)*(1+n*E) := by
    unfold A
    refine (abs_sub _ _).trans ?_
    change |z| ≤ n*E at hz
    change |w| ≤ n*E at hw
    nlinarith [H.growth q hq x z,H.growth q hq x w,abs_nonneg (b (q,x,z)),
      abs_nonneg (b (q,x,w)),mul_le_mul_of_nonneg_left hz C.coe_nonneg,mul_le_mul_of_nonneg_left hw C.coe_nonneg]
  have hB := hgr.trans (show 2*(C:ℝ)*(1+n*E) ≤ 2*(C:ℝ)*(1+n)*E by
    linarith [mul_le_mul_of_nonneg_left he C.coe_nonneg])
  refine ⟨hB.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he'.le),?_⟩
  have h0 : 0 ≤ J K d m₀ κ n x := by unfold J; positivity
  by_cases hl : |z-w| ≤ 1
  · have hu : 1 + |z| + |w| ≤ (1+2*n)*E := by
      change |z| ≤ n*E at hz
      change |w| ≤ n*E at hw
      linarith
    have hj := Real.rpow_le_rpow (by positivity) hu m₀.coe_nonneg
    rw [Real.mul_rpow (by positivity) he'.le,show E^(m₀:ℝ) = exp (κ.val*|x| * m₀) from
      (Real.exp_mul _ _).symm] at hj
    refine (H.diffusion q hq x z w hl).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    refine (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ (K:ℝ)*exp (d*|x|))).trans_eq ?_
    rw [J,show ((d:ℝ)+(m₀:ℝ)*κ.val)*|x| = d*|x| + κ.val*|x| * m₀ by ring,exp_add]
    ring
  have hK' : 2*(C:ℝ) ≤ K := by exact_mod_cast hK
  have hm' : 1 ≤ (m₀:ℝ) := by exact_mod_cast hm
  refine hB.trans (le_trans ?_ (le_mul_of_one_le_right h0
    (Real.one_le_rpow (le_of_not_ge hl) (by assumption))))
  unfold J E
  have hb : 1+n ≤ (1+2*n)^(m₀:ℝ) :=
    (show 1+n ≤ 1+2*n by linarith).trans (Real.self_le_rpow_of_one_le (by linarith) hm')
  have hk : κ.val ≤ (d:ℝ)+(m₀:ℝ)*κ.val :=
    (le_mul_of_one_le_left κ.property.le hm').trans (le_add_of_nonneg_left d.property)
  gcongr

variable (U V : Stopped W b σ τ T κ n)

theorem stopped_drift (H : HorizonBounds b σ γ T C L K d m₀) {q : ℝ≥0} (hq : q ≤ T)
    (ω : Ω) (x : ℝ) : |U.G q ω x - V.G q ω x| ≤ L * |U.U q ω x - V.U q ω x| := by
  by_cases h : 0 < q ∧ ↑q ≤ τ ω
  · simp only [G,Stopped.U,stopField,ite_eq_left h,driftSlice,heatContinuation_before _ h.2]
    exact H.drift q hq x _ _
  simp only [G,stopField,ite_eq_right h,sub_self,abs_zero]
  positivity

theorem pred_residual (h : PositiveExponent) : PredictableField F (U.residual V h) :=
  Residual.pred (predSub U.predB V.predB) (predSub U.predU V.predU) h

theorem residual_bounds (H : HorizonBounds b σ γ T C L K d m₀)
    (hg : γ ∈ Icc (3/4:ℝ) 1) (hK : 2*C ≤ K) (hm : 1 ≤ m₀) (ha : 0 < a)
    (hw : 8*((d:ℝ)+(m₀:ℝ)*κ.val) + 2*κ.val < a) :
    ∃ M, Residual.Bounds P a γ T (U.residual V) M := by
  obtain ⟨ω,hω⟩ := U.bound.exists
  have hn : 0 ≤ n := (mul_nonneg (exp_pos _).le (abs_nonneg _)).trans (hω 0 bot_le 0)
  refine Residual.bounds (predSub U.predB V.predB) (predSub U.predU V.predU) hg
    (residual_integrable (K := K) (C := C) (n := n) ha hw) ?_
  intro q hq
  filter_upwards [U.local_bound,V.local_bound] with ω hu hv x
  have hj : 0 ≤ J K d m₀ κ n x := by unfold J; positivity
  refine ⟨hj,cap_one _ _ _ _,?_⟩
  by_cases h : 0 < q ∧ ↑q ≤ τ ω
  · simp only [B,Stopped.U,stoppedDiffusion,stopField,ite_eq_left h,heatContinuation_before _ h.2]
    exact coeff_bound (by linarith [hg.1]) H hK hm hn hq (hu q hq h.2 x) (hv q hq h.2 x)
  simp only [B,stoppedDiffusion,stopField,ite_eq_right h,sub_self,abs_zero]
  exact ⟨zero_le_one.trans (cap_one _ _ _ _),mul_nonneg hj (by positivity)⟩

end Stopped
end SheTheorem.Linear
