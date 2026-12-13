module
public import SheTheorem.Linear.PointExchange
public import SheTheorem.Moments.TaylorLimit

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


omit [IsProbabilityMeasure P] in
theorem sq_int {f : Ω → ℝ} (h : MemLp f 2 P) : Integrable (fun ω => f ω ^ 2) P :=
  (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h

omit [IsProbabilityMeasure P] in
theorem quad_int (h : ∀ u, MemLp (N u) 2 P) (q : ℕ → ℝ≥0) (n : ℕ) :
    Integrable (quad N q n) P :=
  integrable_finsetSum _ fun _ _ => sq_int ((h _).sub (h _))

theorem quad_mean (h : Martingale N F P) (hs : ∀ u, MemLp (N u) 2 P)
    (hq : Monotone q) (n : ℕ) :
    (∫ ω, quad N q n ω ∂P) + (∫ ω, N (q 0) ω ^ 2 ∂P) =
      ∫ ω, N (q n) ω ^ 2 ∂P := by
  induction n with
  | zero => simp [quad]
  | succ n ih =>
    have hi := (hs (q (n+1))).sub (hs (q n))
    have he := setIntegral_past_mul_increment h hs (hq (Nat.le_succ n)) MeasurableSet.univ
    rw [setIntegral_univ] at he
    have hp : Integrable (fun ω => N (q n) ω * (N (q (n+1)) ω - N (q n) ω)) P :=
      (hs _).integrable_mul hi
    have hx : (∫ ω, N (q (n+1)) ω ^ 2 ∂P) =
        (∫ ω, N (q n) ω ^ 2 ∂P) + (∫ ω, (N (q (n+1)) ω - N (q n) ω)^2 ∂P) +
        2 * ∫ ω, N (q n) ω * (N (q (n+1)) ω - N (q n) ω) ∂P := by
      rw [← integral_const_mul]
      erw [← integral_add (sq_int (hs _)) (sq_int hi),
        ← integral_add ((sq_int (hs _)).add (sq_int hi)) (hp.const_mul 2)]
      apply integral_congr_ae
      filter_upwards [] with ω
      simp only [Pi.add_apply,Pi.sub_apply]
      ring
    have hz : quad N q (n+1) = fun ω => quad N q n ω + (N (q (n+1)) ω - N (q n) ω)^2 :=
      funext fun _ => Finset.sum_range_succ _ _
    rw [hx,he,hz]
    erw [integral_add (quad_int hs _ _) (sq_int hi)]
    simp only [Pi.sub_apply]
    linarith

theorem quad_sq (h : Pair F P N C K) (hq : Monotone q) (n : ℕ) :
    (∫ ω, quad N q n ω ^ 2 ∂P) ≤ 4*K^2 + 8*K^3 := by
  let p : ℕ → ℝ≥0 := fun i => Nat.casesOn (motive := fun _ => ℝ≥0) i 0 q
  have hp : Monotone p := monotone_nat_of_le_succ fun i => by
    cases i with
    | zero => exact bot_le
    | succ j => exact hq (Nat.le_succ j)
  refine le_trans (integral_mono (((h.bq q n).pow 2).int)
    (((h.bq p (n+1)).pow 2).int) ?_) (h.quad_bound hp rfl _)
  intro ω
  apply pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  unfold quad
  rw [Finset.sum_range_succ']
  exact le_add_of_nonneg_right (sq_nonneg _)

omit [IsProbabilityMeasure P] in
theorem stop_limit {Z : ℕ → Ω → ℝ} {X : Ω → ℝ} (hx : MemLp X 2 P)
    (hz : ∀ k, MemLp (Z k) 2 P)
    (he : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, Z k ω = X ω)
    (hb : ∀ k, (∫ ω, Z k ω ^ 2 ∂P) ≤ ∫ ω, X ω ^ 2 ∂P) :
    Tendsto (fun k => ∫ ω, (X ω - Z k ω)^2 ∂P) atTop (𝓝 0) := by
  let g (k : ℕ) (ω : Ω) := (X ω - Z k ω)^2 - 2 * (Z k ω ^ 2 - X ω ^ 2)
  let b (k : ℕ) (ω : Ω) := max 0 (g k ω)
  have hi (k) : Integrable (g k) P :=
    (sq_int (hx.sub (hz k))).sub (((sq_int (hz k)).sub (sq_int hx)).const_mul 2)
  have hi' (k) : Integrable (b k) P := by
    apply (hi k).norm.mono' (aestronglyMeasurable_const.sup (hi k).aestronglyMeasurable)
    filter_upwards with ω
    change ‖b k ω‖ ≤ _
    rw [Real.norm_of_nonneg (show 0 ≤ b k ω from le_max_left ..)]
    exact max_le (norm_nonneg _) (le_abs_self _)
  have hl : Tendsto (fun k => ∫ ω, b k ω ∂P) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ := P)]
    refine tendsto_integral_of_dominated_convergence (fun ω => 4 * X ω ^ 2)
      (fun k => (hi' k).aestronglyMeasurable) ((sq_int hx).const_mul 4) ?_ ?_
    · intro k
      filter_upwards with ω
      rw [Real.norm_of_nonneg (show 0 ≤ b k ω from le_max_left ..)]
      exact max_le (by positivity) (by unfold g; nlinarith [sq_nonneg (X ω + Z k ω)])
    filter_upwards [he] with ω hw
    exact tendsto_const_nhds.congr' (hw.mono fun k hk => by simp [b,g,hk])
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_) hl
  have hh := integral_mono (hi k) (hi' k) (fun _ => le_max_right ..)
  unfold g at hh
  erw [integral_sub (sq_int (hx.sub (hz k))) (((sq_int (hz k)).sub (sq_int hx)).const_mul 2),
    integral_const_mul,integral_sub (sq_int (hz k)) (sq_int hx)] at hh
  simp only [Pi.sub_apply] at hh
  linarith [hb k]


variable [F.IsComplete P] [F.IsRightContinuous]

theorem approximation (h : Decomposition D Y W ε hd x V N) (T : ℝ≥0) :
    ∀ η : ℝ, 0 < η → ∃ (U A : ℝ≥0 → Ω → ℝ) (B : ℝ), Pair F P U A B ∧
      (∫ ω, (N T ω - U T ω)^2 ∂P) < η := by
  let L := heat D.positive hd x
  let H := kernel D Y L ε
  have hp := kernel_pred D Y L ε
  have hf := kernel_mem D Y L ε
  have hl : LocallySquareIntegrable P H := fun q =>
    (ae_lt_top ((hp.measurable_pathEnergy q).mono (F.le q) le_rfl)
      (pathEnergy_finite hp hf q)).mono fun _ hw => hw.ne
  let U := Nstop W hp hl T
  have hu := stopped_pair W hp hl T
  have he : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, U k T ω = N T ω := by
    filter_upwards [Nstop_eventually W hp hl T,
      localIntegral_eq_continuous_version W hp hl hf h.continuous h.noise] with ω hw hz
    exact hw.mono fun k hk => hk.trans (hz T)
  have hi : ∀ k, MemLp (U k T) 2 P := fun k => MemLp.mono_exponent ((hu k).bn T) le_top
  have hb (k) : (∫ ω, U k T ω ^ 2 ∂P) ≤ ∫ ω, N T ω ^ 2 ∂P := by
    have hs := (hu k).exchange (show (0:ℝ≥0) ≤ T from bot_le)
      (measurable_const (a := (1:ℝ))) (memLp_const _)
    have ht := h.exchange (show (0:ℝ≥0) ≤ T from bot_le)
      (measurable_const (a := (1:ℝ))) (memLp_const _)
    simp only [(hu k).start,(hu k).zero,Pi.zero_apply,sub_zero,one_mul] at hs
    simp only [one_mul,realEnergy_zero,Pi.zero_apply,sub_zero] at ht
    have hz := h.noise 0
    rw [integralUpTo_zero] at hz
    have hn : (∫ ω, N T ω ^ 2 ∂P) = ∫ ω, realEnergy H T ω ∂P := by
      refine Eq.trans (integral_congr_ae ?_) ht
      filter_upwards [hz.trans (Lp.coeFn_zero _ _ _)] with ω hw
      simp [hw]
    rw [hn]
    exact hs.le.trans (integral_mono_ae ((hu k).bc T).int (integrable_realEnergy hp hf T)
      (Cstop_le W hp hl T k))
  intro η hη
  obtain ⟨k,hk⟩ := ((stop_limit (h.square_noise T) hi he hb).eventually (gt_mem_nhds hη)).exists
  exact ⟨_,_,_,hu k,hk⟩

end SheTheorem.Linear.Ito
