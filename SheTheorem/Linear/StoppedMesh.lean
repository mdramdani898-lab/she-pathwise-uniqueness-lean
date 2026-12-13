module
public import SheTheorem.Linear.StoppedBlock
public import SheTheorem.Linear.MeshError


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
open Mesh TestMesh
variable (U V : Stopped W b σ τ T κ n) (ha : 0 < a) (hk : 2*κ.val < a)
    (ht : 0 < t) (htT : t ≤ T)

def tick (t : ℝ≥0) (N j : ℕ) : ℝ≥0 := ⟨node t N j,nonneg _ _ _⟩

theorem tick_le (htT : t ≤ T) {N j : ℕ} (hj : j ≤ N+1) : tick t N j ≤ T :=
  le_trans (b := t) (le_end t N hj) htT

theorem tick_mono (t : ℝ≥0) (N j : ℕ) : tick t N j ≤ tick t N (j+1) :=
  mono t N (Nat.le_succ j)

/-- The actual expected weighted L¹ error on block j, not its majorant. -/
def epsilon (N j : ℕ) : ℝ :=
  if hj : j < N+1 then
    expectedL1 (U.discrepancy V ha hk (tick_le htT (N := N) hj.le)
      (tick_le htT (N := N) (Nat.succ_le_of_lt hj)) (width ht N) (tick t N (j+1)))
  else 0

theorem gap_zero : U.gap V ha hk 0 = weightedL1 a U.f V.f := by
  rw [gap,Real.toNNReal_zero,expectedL1_sub (U.reprX ha hk (r := 0) bot_le) (V.reprX ha hk (r := 0) bot_le)]
  simp only [mul_zero,neg_zero,exp_zero,one_mul]
  refine (integral_congr_ae (g := fun _ => weightedL1 a U.f V.f) ?_).trans (by simp)
  filter_upwards [U.weak.initial,V.weak.initial] with ω hu hv
  rw [Stopped.U,Stopped.U,heatContinuation_before _ (by exact bot_le),
    heatContinuation_before _ (by exact bot_le),funext hu,funext hv]

/-- Telescoping (22) after bounding the discount on the error by one. -/
theorem mesh_step (H : HorizonBounds b σ γ T C L K d m₀) (N : ℕ) :
    U.gap V ha hk t ≤ weightedL1 a U.f V.f +
      L * (∫ q in Ioc (0:ℝ) t, U.gap V ha hk q) +
        ∑ j ∈ Finset.range (N+1), U.epsilon V ha hk ht htT N j := by
  let g := U.gap V ha hk
  have hi : IntegrableOn g (Ioc (0:ℝ) t) := U.gap_integrable V ha hk 0 t
  have he : ∀ j ∈ Finset.range (N+1), g (node t N (j+1)) - g (node t N j) ≤
      L * (∫ q in Ioc (node t N j) (node t N (j+1)), g q) +
        U.epsilon V ha hk ht htT N j := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [epsilon,dite_eq_left hj',sub_le_iff_le_add,add_comm _ (g (node t N j)),← add_assoc]
    exact U.gap_step V ha hk _ _ (width ht N) H (tick_mono t N j)
  have hsum := Finset.sum_le_sum he
  rw [Finset.sum_range_sub (fun j => g (node t N j)),node_end,node_zero,
    Finset.sum_add_distrib,← Finset.mul_sum,sum_blocks hi N,sub_le_iff_le_add,
    add_comm,← add_assoc] at hsum
  rw [← U.gap_zero V ha hk]
  exact hsum

/-- Equation (23), including the critical exponent, for the true auxiliary errors. -/
theorem epsilon_limit (H : HorizonBounds b σ γ T C L K d m₀) (hg : γ ∈ Icc (3/4:ℝ) 1)
    (hw : 8*((d:ℝ)+(max (m₀:ℝ) 1)*κ.val) + 2*κ.val < a) :
    Tendsto (fun N => (∑ j ∈ Finset.range (N+1), U.epsilon V ha hk ht htT N j) /
      (width ht N).val^(γ-3/4)) atTop (𝓝 0) ∧
    Tendsto (fun N => ∑ j ∈ Finset.range (N+1), U.epsilon V ha hk ht htT N j)
      atTop (𝓝 0) := by
  obtain ⟨M,hB⟩ := U.residual_bounds V (enlarge H) hg (le_max_right _ _)
    (le_max_right _ _) ha hw
  apply vanish ht htT hg.1 (U.pred_residual V) hB
  have hlim := (((shrink ht).const_mul (a^2)).div_const 4).rexp
  simp only [mul_zero,zero_div,exp_zero] at hlim
  have hπ : 1 < √π := one_lt_sqrt_two.trans_le (sqrt_le_sqrt two_le_pi)
  filter_upwards [hlim.eventually (gt_mem_nhds hπ)] with N hN j hj
  rw [epsilon,dite_eq_left hj,integral_Ioc_eq_integral_Ioo]
  refine ⟨integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _,?_⟩
  have hh : (tick t N (j+1):ℝ) - tick t N j ≤ (width ht N).val := by
    change node t N (j+1) - node t N j ≤ (t:ℝ)/((N:ℝ)+1)
    unfold node
    push_cast
    exact le_of_eq (by ring)
  exact U.discrepancy_l1 V ha hk _ _ (width ht N) (tick_mono t N j) hh hN.le hB

theorem integral_gap (H : HorizonBounds b σ γ T C L K d m₀) (hg : γ ∈ Icc (3/4:ℝ) 1)
    (hw : 8*((d:ℝ)+(max (m₀:ℝ) 1)*κ.val) + 2*κ.val < a) (htT : t ≤ T) :
    U.gap V ha hk t ≤ weightedL1 a U.f V.f + L * ∫ q in Ioc (0:ℝ) t, U.gap V ha hk q := by
  rcases eq_or_lt_of_le (bot_le : 0 ≤ t) with h|h
  · subst t; simp [U.gap_zero V ha hk]
  have he := (U.epsilon_limit V ha hk h htT H hg hw).2
  have hl := he.const_add (weightedL1 a U.f V.f + L * ∫ q in Ioc (0:ℝ) t, U.gap V ha hk q)
  rw [add_zero] at hl
  exact ge_of_tendsto hl (Eventually.of_forall (U.mesh_step V ha hk h htT H))

end Stopped
end SheTheorem.Linear
