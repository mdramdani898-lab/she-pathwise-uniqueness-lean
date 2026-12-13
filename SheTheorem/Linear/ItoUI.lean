module
public import SheTheorem.Linear.ItoStop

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


theorem bpair {f g : Ω → ℝ} (hf : MemLp f ∞ P) (hg : Integrable g P) :
    Integrable (fun ω => f ω * g ω) P :=
  (show MemLp (f*g) 1 P from MemLp.mul hf (memLp_one_iff_integrable.mpr hg)).integrable le_rfl

theorem qnn (U : ℝ≥0 → Ω → ℝ) (q : ℕ → ℝ≥0) (n : ℕ) (ω : Ω) : 0 ≤ quad U q n ω :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem qbound (U : ℝ≥0 → Ω → ℝ) (q : ℕ → ℝ≥0) (n : ℕ) (ω : Ω) :
    quad N q n ω ≤ 2 * quad U q n ω + 2 * quad (N-U) q n ω := by
  unfold quad
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg ((N (q (i+1)) ω - N (q i) ω) - 2 * (U (q (i+1)) ω - U (q i) ω))]

variable {G : ℕ → Ω → ℝ} {p : ℕ → ℕ → ℝ≥0} {l : ℕ → ℕ}

theorem bounded_limit (h : Pair F P N C K) (hp : ∀ n, Monotone (p n)) (l : ℕ → ℕ)
    (hg : ∀ n, MemLp (G n) ∞ P) (hb : ∀ n ω, G n ω ∈ Icc (0:ℝ) 12)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun n => G n ω) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, G n ω * quad N (p n) (l n) ω ∂P) atTop (𝓝 0) := by
  have he : Tendsto (fun n => ∫ ω, (G n ω)^2 ∂P) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ := P)]
    refine tendsto_integral_of_dominated_convergence (fun _ => (12:ℝ)^2)
      (fun n => (hg n).aestronglyMeasurable.pow 2) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards with ω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hb n ω).1 (hb n ω).2 _
    filter_upwards [hl] with ω hw using by simpa using hw.pow 2
  have he' := he.sqrt.mul_const (√(4*K^2 + 8*K^3))
  rw [sqrt_zero,zero_mul] at he'
  refine squeeze_zero (fun n => integral_nonneg fun ω => mul_nonneg (hb n ω).1 (qnn ..))
    (fun n => ?_) he'
  have hu := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun ω => (hb n ω).1) (Eventually.of_forall (qnn N (p n) (l n)))
    (MemLp.mono_exponent (hg n) le_top) (MemLp.mono_exponent (h.bq _ _) le_top)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (quad_sq h (hp n) _)) (sqrt_nonneg _))

variable [F.IsComplete P] [F.IsRightContinuous]

/-- Uniform absolute continuity of the realized energy along arbitrary grids,
tested against bounded weights vanishing almost surely. -/
theorem quad_ui (h : Decomposition D Y W ε hd x V N) (hp : ∀ n, Monotone (p n))
    (hend : ∀ n, p n (l n) = r)
    (hg : ∀ n, MemLp (G n) ∞ P) (hb : ∀ n ω, G n ω ∈ Icc (0:ℝ) 12)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun n => G n ω) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, G n ω * quad N (p n) (l n) ω ∂P) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨U,A,K',hu,he⟩ := approximation h r (η/48) (by positivity)
  have hm (t) : MemLp ((N-U) t) 2 P := (h.square_noise t).sub (MemLp.mono_exponent (hu.bn t) (show (2:ℝ≥0∞) ≤ ∞ from le_top))
  filter_upwards [(bounded_limit hu hp l hg hb hl).eventually
    (gt_mem_nhds (show 0 < η/4 by positivity))] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun ω => mul_nonneg (hb n ω).1 (qnn ..))]
  have hi := bpair (hg n) (quad_int h.square_noise (p n) (l n))
  have hj := bpair (hg n) (hu.bq (p n) (l n)).int
  have hk := quad_int hm (p n) (l n)
  refine lt_of_le_of_lt (integral_mono hi ((hj.const_mul 2).add (hk.const_mul 24)) ?_) ?_
  · intro ω
    simp only [Pi.add_apply]
    have hw := hb n ω
    have h₁ := mul_le_mul_of_nonneg_left (qbound (N := N) U (p n) (l n) ω) hw.1
    have h₂ := mul_le_mul_of_nonneg_right hw.2 (qnn (N-U) (p n) (l n) ω)
    linarith
  erw [integral_add (hj.const_mul 2) (hk.const_mul 24),integral_const_mul,integral_const_mul]
  have eq := quad_mean (h.mart.sub hu.mart) hm (hp n) (l n)
  rw [hend n] at eq
  have hz : (∫ ω, quad (N-U) (p n) (l n) ω ∂P) ≤ ∫ ω, (N r ω - U r ω)^2 ∂P :=
    (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)).trans_eq eq
  linarith

end SheTheorem.Linear.Ito
