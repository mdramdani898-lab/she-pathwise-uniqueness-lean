module
public import SheTheorem.Linear.ItoPaths
public import SheTheorem.Linear.PointPhysical

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear.Ito
open Moments Point

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {N C V : ℝ≥0 → Ω → ℝ} {s t r : ℝ≥0} {a δ x : ℝ}
    {W : WhiteNoise P F} {ε : ℝ≥0} {D : Data P F s t a} {Y : Trial P F s t a}
    {hd : 0 < δ} {K : ℝ} {q : ℕ → ℝ≥0}

abbrev Kδ (D : Data P F s t a) (Y : Trial P F s t a) (ε : ℝ≥0) (hd : 0 < δ) (x : ℝ) :=
  kernel D Y (heat D.positive hd x) ε

def rem (V N : ℝ≥0 → Ω → ℝ) (ω : Ω) (i j : ℝ≥0) :=
  ψ (V i ω + (N j ω - N i ω)) - ψ (V i ω) - ψ₁ (V i ω) * (N j ω - N i ω) -
    (1/2:ℝ) * ψ₂ (V i ω) * (N j ω - N i ω)^2

variable (h : Decomposition D Y W ε hd x V N) {i j : ℝ≥0}

omit [IsProbabilityMeasure P] in
theorem ψ_int {f : Ω → ℝ} (hf : Integrable f P) : Integrable (fun ω => ψ (f ω)) P := by
  refine hf.norm.mono' (cont₀.comp_aestronglyMeasurable hf.aestronglyMeasurable) ?_
  filter_upwards with ω
  simpa only [Real.norm_eq_abs,show ψ 0 = 0 by norm_num [ψ,neg],sub_zero] using lip (f ω) 0

include h
theorem v_int (hi : i ∈ Icc s t) : Integrable (V i) P := by
  have hm := ((initial_mem D hd x).add (primitive_mem D Y hd x hi.2)).add (h.square_noise i)
  exact (hm.integrable (by norm_num)).congr (h.identity.mono fun ω hw => (hw.2.2 i hi).symm)

theorem v_meas (hi : i ∈ Icc s t) : Measurable (V i) :=
  (h.adapted i hi).mono (F.le i) le_rfl

theorem c_int (i : ℝ≥0) : Integrable (realEnergy (Kδ D Y ε hd x) i) P :=
  by
    have hi := (sq_int (h.square_noise i)).sub (h.compensated.integrable i)
    simpa only [Pi.sub_def,compensatedSquare,sub_sub_cancel] using! hi

theorem step (hi : i ∈ Icc s t) (hj : j ∈ Icc s t) (hij : i ≤ j) :
    Integrable (fun ω => move V N ω i j) P ∧
    Integrable (fun ω => charge V (realEnergy (Kδ D Y ε hd x)) ω i j) P ∧
    Integrable (fun ω => rem V N ω i j) P ∧
    (∫ ω, ψ (V j ω) ∂P) - (∫ ω, ψ (V i ω) ∂P) =
      (∫ ω, move V N ω i j ∂P) + (1/2:ℝ) *
        (∫ ω, charge V (realEnergy (Kδ D Y ε hd x)) ω i j ∂P) +
        ∫ ω, rem V N ω i j ∂P := by
  let G := Kδ D Y ε hd x
  have h₁ : Measurable[F i] (fun ω => ψ₁ (V i ω)) := cont₁.measurable.comp (h.adapted i hi)
  have h₂ : Measurable[F i] (fun ω => ψ₂ (V i ω)) := cont₂.measurable.comp (h.adapted i hi)
  have b₁ : MemLp (fun ω => ψ₁ (V i ω)) ∞ P :=
    MemLp.of_bound (h₁.mono (F.le i) le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall fun _ => abs₁ _)
  have b₂ : MemLp (fun ω => ψ₂ (V i ω)) ∞ P :=
    MemLp.of_bound (h₂.mono (F.le i) le_rfl).aestronglyMeasurable 6
      (Eventually.of_forall fun _ => by
        rw [Real.norm_of_nonneg (bounds _).2.1]; exact (bounds _).2.2)
  have hΔ := (h.square_noise j).sub (h.square_noise i)
  have hΔ' := hΔ.integrable (by norm_num)
  have hU := ψ_int ((v_int h hi).add hΔ')
  have hi' := ψ_int (v_int h hi)
  have hj' := ψ_int (v_int h hj)
  have hA := bpair b₁ hΔ'
  have hB := bpair b₂ (sq_int hΔ)
  have hC := bpair b₂ ((c_int h j).sub (c_int h i))
  have e₁ := mean_zero h.mart hij h₁ b₁
  have e₂ := h.exchange hij h₂ b₂
  have hr : (fun ω => rem V N ω i j) = fun ω =>
      (ψ ((V i + (N j - N i)) ω) - ψ (V i ω) - ψ₁ (V i ω) * (N j - N i) ω) -
        (1/2:ℝ) * (ψ₂ (V i ω) * (N j - N i) ω^2) := by
    funext ω
    simp only [rem,Pi.add_apply,Pi.sub_apply,mul_assoc]
  rw [hr]
  refine ⟨hj'.sub hU,hC,((hU.sub hi').sub hA).sub (hB.const_mul (1/2:ℝ)),?_⟩
  unfold move charge
  erw [integral_sub hj' hU,integral_sub ((hU.sub hi').sub hA) (hB.const_mul (1/2:ℝ)),
    integral_sub (hU.sub hi') hA,integral_sub hU hi',integral_const_mul]
  simp only [Pi.sub_apply,Pi.add_apply]
  rw [e₁,e₂]
  ring

omit h [IsProbabilityMeasure P] in
theorem sums_integral {E : Ω → ℝ≥0 → ℝ≥0 → ℝ} (hr : r ∈ Icc s t) (n : ℕ)
    (hi : ∀ i j, i ∈ Icc s t → j ∈ Icc s t → i ≤ j → Integrable (fun ω => E ω i j) P) :
    Integrable (fun ω => sums s r (E ω) n) P ∧
    (∫ ω, sums s r (E ω) n ∂P) = sums s r (fun i j => ∫ ω, E ω i j ∂P) n := by
  have hh (i) (he : i ∈ Finset.range (2^n)) :
      Integrable (fun ω => E ω (grid s r n i) (grid s r n (i+1))) P := by
    have hw := Finset.mem_range.mp he
    have hm := Icc_subset_Icc (le_refl s) hr.2
    exact hi _ _ (hm (inside hr.1 n hw.le)) (hm (inside hr.1 n hw)) (ascending s r n (Nat.le_succ i))
  exact ⟨integrable_finsetSum _ hh,integral_finsetSum _ hh⟩

theorem discrete (hr : r ∈ Icc s t) (n : ℕ) :
    (∫ ω, ψ (V r ω) ∂P) - (∫ ω, ψ (V s ω) ∂P) =
      (∫ ω, sums s r (move V N ω) n ∂P) +
      (1/2:ℝ) * (∫ ω, sums s r (charge V (realEnergy (Kδ D Y ε hd x)) ω) n ∂P) +
      ∫ ω, sums s r (rem V N ω) n ∂P := by
  rw [(sums_integral hr n (fun _ _ hi hj hij => (step h hi hj hij).1)).2,
    (sums_integral hr n (fun _ _ hi hj hij => (step h hi hj hij).2.1)).2,
    (sums_integral hr n (fun _ _ hi hj hij => (step h hi hj hij).2.2.1)).2]
  unfold sums
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  have he := Finset.sum_range_sub (fun i => ∫ ω, ψ (V (grid s r n i) ω) ∂P) (2^n)
  rw [finish hr.1,start] at he
  refine he.symm.trans (Finset.sum_congr rfl fun i hi => ?_)
  have hw := Finset.mem_range.mp hi
  have hm := Icc_subset_Icc (le_refl s) hr.2
  exact (step h (hm (inside hr.1 n hw.le)) (hm (inside hr.1 n hw))
    (ascending s r n (Nat.le_succ i))).2.2.2

end SheTheorem.Linear.Ito
