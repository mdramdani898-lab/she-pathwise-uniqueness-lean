module
public import SheTheorem.Moments.DoubleStop

@[expose] public section
open MeasureTheory Set Filter Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace SheTheorem.Moments

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {N C : ℝ≥0 → Ω → ℝ} {K : ℝ}
    {f g : Ω → ℝ} {s t : ℝ≥0}

def B (P : Measure Ω) (f : Ω → ℝ) := MemLp f ∞ P

theorem B.mul (hf : B P f) (hg : B P g) : B P (fun ω => f ω * g ω) := MemLp.fun_mul hf hg
theorem B.sub (hf : B P f) (hg : B P g) : B P (fun ω => f ω - g ω) := MemLp.sub hf hg
theorem B.add (hf : B P f) (hg : B P g) : B P (fun ω => f ω + g ω) := MemLp.add hf hg
theorem B.scale (hf : B P f) (c : ℝ) : B P (fun ω => c * f ω) := MemLp.const_mul hf _
theorem B.pow [IsFiniteMeasure P] (hf : B P f) (n : ℕ) : B P (fun ω => f ω ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact memLp_const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

variable [IsProbabilityMeasure P]
theorem B.int (hf : B P f) : Integrable f P := MemLp.integrable le_top hf

theorem mean_zero (hm : Martingale N F P) (hst : s ≤ t)
    (hf : Measurable[F s] f) (bf : B P f) :
    (∫ ω, f ω * (N t ω - N s ω) ∂P) = 0 := by
  have hd := (hm.integrable t).sub (hm.integrable s)
  have hi : Integrable (f * (N t - N s)) P :=
    (show MemLp _ 1 P from MemLp.mul bf (memLp_one_iff_integrable.mpr hd)).integrable le_rfl
  have he : P[N t - N s | F s] =ᵐ[P] 0 := by
    refine (condExp_sub (hm.integrable t) (hm.integrable s) _).trans ?_
    filter_upwards [hm.2 s t hst, hm.2 s s le_rfl] with ω ht hs
    simp only [Pi.sub_apply,ht,hs,sub_self,Pi.zero_apply]
  have hz : P[f * (N t - N s) | F s] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hf.stronglyMeasurable hi hd,he]
      with ω hω e
    simp only [hω,Pi.mul_apply,e,Pi.zero_apply,mul_zero]
  change (∫ ω, (f * (N t - N s)) ω ∂P) = 0
  rw [← integral_condExp (F.le s), integral_congr_ae hz]
  simp

namespace Pair
variable (h : Pair F P N C K)
include h
theorem bn (s : ℝ≥0) : B P (N s) :=
  MemLp.of_bound (h.mart.integrable s).aestronglyMeasurable K
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h.bound s ω)

omit [IsProbabilityMeasure P] in
theorem cpos (s : ℝ≥0) : ∀ᵐ ω ∂P, 0 ≤ C s ω := by
  filter_upwards [h.energy] with ω he
  simpa [h.zero] using he.1 (show (0:ℝ≥0) ≤ s from bot_le)

theorem bc (s : ℝ≥0) : B P (C s) := by
  have hm := ((h.bn s).pow 2).int.sub (h.square.integrable s)
  simp only [Pi.sub_def,sub_sub_cancel] at hm
  apply MemLp.of_bound hm.aestronglyMeasurable K
  filter_upwards [h.energy,h.cpos s] with ω he hp
  rw [Real.norm_of_nonneg hp]
  exact he.2.2 s

theorem exchange (hst : s ≤ t) (hf : Measurable[F s] f) (bf : B P f) :
    (∫ ω, f ω * (N t ω - N s ω)^2 ∂P) = ∫ ω, f ω * (C t ω - C s ω) ∂P := by
  have hz := mean_zero h.square hst hf bf
  have hy := mean_zero h.mart hst ((measurable_const (a := (2:ℝ))).mul
    (hf.mul (h.mart.1 s).measurable)) ((bf.mul (h.bn s)).scale 2)
  have b (u) := ((h.bn u).pow 2).sub (h.bc u)
  apply sub_eq_zero.mp
  rw [← integral_sub (bf.mul (((h.bn t).sub (h.bn s)).pow 2)).int
    (bf.mul ((h.bc t).sub (h.bc s))).int]
  have e := integral_sub (bf.mul ((b t).sub (b s))).int
    (((bf.mul (h.bn s)).scale 2).mul ((h.bn t).sub (h.bn s))).int
  simp only [Pi.mul_apply] at hy
  rw [hz,hy,sub_zero] at e
  refine Eq.trans (integral_congr_ae ?_) e
  filter_upwards with ω
  ring
end Pair

def quad (N : ℝ≥0 → Ω → ℝ) (q : ℕ → ℝ≥0) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range n, (N (q (i+1)) ω - N (q i) ω)^2

namespace Pair
variable (h : Pair F P N C K) {q : ℕ → ℝ≥0}
include h

theorem bq (q : ℕ → ℝ≥0) (n : ℕ) : B P (quad N q n) :=
  memLp_finsetSum _ fun _ _ => ((h.bn _).sub (h.bn _)).pow 2

omit [IsProbabilityMeasure P] in
theorem mq (hq : Monotone q) (n : ℕ) : Measurable[F (q n)] (quad N q n) := by
  apply Finset.measurable_fun_sum
  intro i hi
  have hu := Finset.mem_range.mp hi
  exact (((h.mart.1 _).mono (F.mono (hq hu))).measurable.sub
    ((h.mart.1 _).mono (F.mono (hq hu.le))).measurable).pow_const 2

/-- Uniform second moment of realized quadratic variation. The cross term
with the past is evaluated by the compensated-square martingale. -/
theorem quad_bound (hq : Monotone q) (h0 : q 0 = 0) (n : ℕ) :
    (∫ ω, quad N q n ω ^ 2 ∂P) ≤ 4*K^2 + 8*K^3 := by
  let V (i : ℕ) (ω : Ω) := quad N q i ω ^ 2 -
    (2 * quad N q i ω + 4*K^2) * C (q i) ω
  let U (i : ℕ) (ω : Ω) := 2 * quad N q i ω + 4*K^2
  have bu (i) : B P (U i) :=
    ((h.bq q i).scale 2).add (show B P (fun _ => 4*K^2) from memLp_const _)
  have bv (i) : B P (V i) := ((h.bq q i).pow 2).sub ((bu i).mul (h.bc _))
  have hV : (∫ ω, V n ω ∂P) ≤ 0 := by
    induction n with
    | zero => simp [V,quad,h0,h.zero]
    | succ i ih =>
      have hs := hq (Nat.le_succ i)
      have hu : Measurable[F (q i)] (U i) :=
        (measurable_const.mul (h.mq hq i)).add measurable_const
      have e := h.exchange hs hu (bu i)
      have a := (bu i).mul (((h.bn (q (i+1))).sub (h.bn (q i))).pow 2)
      have b := (bu i).mul ((h.bc (q (i+1))).sub (h.bc (q i)))
      have z := integral_mono_ae (bv (i+1)).int ((bv i).add (a.sub b)).int
      refine (z ?_).trans ?_
      · filter_upwards [h.cpos (q (i+1))] with ω hc
        have hd := abs_sub (N (q (i+1)) ω) (N (q i) ω)
        have he := hd.trans (add_le_add (h.bound _ _) (h.bound _ _))
        have hd2 := sq_le_sq.mpr (he.trans (le_abs_self _))
        have hd4 := mul_le_mul_of_nonneg_right hd2 (sq_nonneg (N (q (i+1)) ω - N (q i) ω))
        have eq : quad N q (i+1) ω = quad N q i ω + (N (q (i+1)) ω - N (q i) ω)^2 :=
          Finset.sum_range_succ _ _
        simp only [V,U,eq]
        linarith only [hd4,mul_nonneg (sq_nonneg (N (q (i+1)) ω - N (q i) ω)) hc]
      rw [integral_add (bv i).int (a.sub b).int,integral_sub a.int b.int,e,sub_self,add_zero]
      exact ih
  have z := integral_mono_ae ((h.bq q n).pow 2).int
    (((bv n).scale 2).int.add (integrable_const (4*K^2+8*K^3)))
  refine (z ?_).trans ?_
  · filter_upwards [h.energy,h.cpos (q n)] with ω he hc
    have hd := he.2.2 (q n)
    simp only [V,Pi.add_apply]
    nlinarith only [sq_nonneg (quad N q n ω - 2*C (q n) ω),
      pow_le_pow_left₀ hc hd 2,mul_le_mul_of_nonneg_left hd (sq_nonneg K)]
  simp only [Pi.add_apply]
  rw [integral_add ((bv n).scale 2).int (integrable_const _),integral_const_mul]
  simp
  linarith
end Pair

def rem10 (x y : ℝ) := y^10 - x^10 - (10*x^9*(y-x) + 45*(x^8*(y-x)^2))

theorem rem10_bound (K : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x y : ℝ, |x| ≤ K → |y| ≤ K →
      |rem10 x y| ≤ D * |y-x| * (y-x)^2 := by
  let L (x y : ℝ) := y^7 + 3*x*y^6 + 6*x^2*y^5 + 10*x^3*y^4 +
    15*x^4*y^3 + 21*x^5*y^2 + 28*x^6*y + 36*x^7
  have hc : Continuous (fun p : ℝ × ℝ => L p.1 p.2) := by unfold L; fun_prop
  obtain ⟨D,hD⟩ := ((isCompact_Icc (a := -K) (b := K)).prod
    (isCompact_Icc (a := -K) (b := K))).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|D|,abs_nonneg _,fun x y hx hy => ?_⟩
  have hl : |L x y| ≤ |D| := (hD (x,y) ⟨abs_le.mp hx,abs_le.mp hy⟩).trans (le_abs_self _)
  rw [show rem10 x y = L x y * (y-x) * (y-x)^2 by unfold rem10 L; ring,
    abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (y-x))]
  gcongr

def weightedSum (N C : ℝ≥0 → Ω → ℝ) (q : ℕ → ℝ≥0) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range n, N (q i) ω ^ 8 * (C (q (i+1)) ω - C (q i) ω)

def errorSum (N : ℝ≥0 → Ω → ℝ) (q : ℕ → ℝ≥0) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range n, rem10 (N (q i) ω) (N (q (i+1)) ω)

namespace Pair
variable (h : Pair F P N C K) {q : ℕ → ℝ≥0}
include h

theorem br (s t) : B P (fun ω => rem10 (N s ω) (N t ω)) :=
  (((h.bn t).pow 10).sub ((h.bn s).pow 10)).sub
    (((((h.bn s).pow 9).scale 10).mul ((h.bn t).sub (h.bn s))).add
    ((((h.bn s).pow 8).mul (((h.bn t).sub (h.bn s)).pow 2)).scale 45))

theorem bw (q : ℕ → ℝ≥0) (n) : B P (weightedSum N C q n) :=
  memLp_finsetSum _ fun _ _ => ((h.bn _).pow 8).mul ((h.bc _).sub (h.bc _))

theorem be (q : ℕ → ℝ≥0) (n) : B P (errorSum N q n) :=
  memLp_finsetSum _ fun _ _ => h.br _ _

theorem taylor_step (hst : s ≤ t) :
    (∫ ω, rem10 (N s ω) (N t ω) ∂P) =
      (∫ ω, N t ω ^ 10 ∂P) - (∫ ω, N s ω ^ 10 ∂P) -
        45 * (∫ ω, N s ω ^ 8 * (C t ω - C s ω) ∂P) := by
  have d := (h.bn t).sub (h.bn s)
  have a := (((h.bn s).pow 9).scale 10).mul d
  have b := ((h.bn s).pow 8).mul (d.pow 2)
  have hu : Measurable[F s] (fun ω => 10 * N s ω ^ 9) :=
    measurable_const.mul ((h.mart.1 s).measurable.pow_const _)
  have hv : Measurable[F s] (fun ω => N s ω ^ 8) := (h.mart.1 s).measurable.pow_const _
  unfold rem10
  rw [integral_sub (((h.bn t).pow 10).sub ((h.bn s).pow 10)).int (a.add (b.scale 45)).int,
    integral_sub ((h.bn t).pow 10).int ((h.bn s).pow 10).int,integral_add a.int (b.scale 45).int,
    mean_zero h.mart hst hu (((h.bn s).pow 9).scale 10),zero_add,integral_const_mul,
    h.exchange hst hv ((h.bn s).pow 8)]

theorem taylor_grid (hq : Monotone q) (h0 : q 0 = 0) (n : ℕ) :
    (∫ ω, errorSum N q n ω ∂P) =
      (∫ ω, N (q n) ω ^ 10 ∂P) - 45 * (∫ ω, weightedSum N C q n ω ∂P) := by
  induction n with
  | zero => simp [errorSum,weightedSum,h0,h.start]
  | succ i ih =>
    have ee : errorSum N q (i+1) = fun ω => errorSum N q i ω +
        rem10 (N (q i) ω) (N (q (i+1)) ω) := funext fun _ => Finset.sum_range_succ _ _
    have ew : weightedSum N C q (i+1) = fun ω => weightedSum N C q i ω +
        N (q i) ω ^ 8 * (C (q (i+1)) ω - C (q i) ω) := funext fun _ => Finset.sum_range_succ _ _
    rw [ee,ew,integral_add (h.be q i).int (h.br ..).int,integral_add (h.bw q i).int
      (((h.bn _).pow 8).mul ((h.bc _).sub (h.bc _))).int,ih,h.taylor_step (hq (Nat.le_succ i))]
    ring
end Pair
end SheTheorem.Moments
