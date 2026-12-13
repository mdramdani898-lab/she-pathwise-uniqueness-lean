module
public import SheTheorem.Linear.PointSemimartingale
public import SheTheorem.Moments.TaylorGrid

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear.Point
open WeightedConvolution HilbertIntegral

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t r q : ℝ≥0} {a δ : ℝ}
    {W : WhiteNoise P F} {ε : ℝ≥0} {u : Lp ℝ 2 P} {v : FieldL2 P}
    (D : Data P F s t a) (Y : Trial P F s t a)

variable {D Y} {V N : ℝ≥0 → Ω → ℝ} {x : ℝ} {hd : 0 < δ}
  {f : Ω → ℝ} {i j : ℝ≥0}

theorem Decomposition.square_noise (h : Decomposition D Y W ε hd x V N) (q : ℝ≥0) :
    MemLp (N q) 2 P := (Lp.memLp _).ae_eq (h.noise q).symm

theorem past_orthogonal (hm : Martingale N F P) (hij : i ≤ j)
    (hf : Measurable[F i] f) (hi : Integrable (f * (N j - N i)) P) :
    (∫ ω, f ω * (N j ω - N i ω) ∂P) = 0 := by
  have hd := (hm.integrable j).sub (hm.integrable i)
  have he := condExp_mul_of_stronglyMeasurable_left hf.stronglyMeasurable hi hd
  have hz : P[f * (N j - N i) | F i] =ᵐ[P] 0 := by
    filter_upwards [he,condExp_sub (hm.integrable j) (hm.integrable i) (F i),
      hm.2 i j hij,hm.2 i i le_rfl] with ω hw hu hv ht
    simp only [hw,hu,Pi.mul_apply,Pi.sub_apply,hv,ht,sub_self,mul_zero,Pi.zero_apply]
  change (∫ ω, (f * (N j - N i)) ω ∂P) = 0
  rw [← integral_condExp (F.le i),integral_congr_ae hz]
  simp

private theorem bounded_pair {g : Ω → ℝ} (hf : MemLp f ∞ P) (hg : Integrable g P) :
    Integrable (fun ω => f ω * g ω) P :=
  (show MemLp (f*g) 1 P from MemLp.mul hf (memLp_one_iff_integrable.mpr hg)).integrable le_rfl

/-- The conditional second moment step in the Itô expectation argument.
Only the past test is bounded. The actual N need not be bounded or in L⁴. -/
theorem Decomposition.exchange (h : Decomposition D Y W ε hd x V N)
    (hij : i ≤ j) (hf : Measurable[F i] f) (bf : MemLp f ∞ P) :
    (∫ ω, f ω * (N j ω - N i ω)^2 ∂P) =
      ∫ ω, f ω * (realEnergy (kernel D Y (heat D.positive hd x) ε) j ω -
        realEnergy (kernel D Y (heat D.positive hd x) ε) i ω) ∂P := by
  let C := realEnergy (kernel D Y (heat D.positive hd x) ε)
  have hc (q) : Integrable (C q) P := integrable_realEnergy (kernel_pred _ _ _ _) (kernel_mem _ _ _ _) q
  have hs := h.square_noise i
  have hm := (h.square_noise j).sub hs
  have hi := bounded_pair bf ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm)
  have he := bounded_pair bf ((hc j).sub (hc i))
  have hb := bounded_pair bf ((h.compensated.integrable j).sub (h.compensated.integrable i))
  let g (ω : Ω) := 2 * (f ω * N i ω)
  have hg : MemLp g 2 P := (show MemLp (f*N i) 2 P from MemLp.mul bf hs).const_mul 2
  have ha := hg.integrable_mul hm
  have hz := Moments.mean_zero h.compensated hij hf bf
  have hy := past_orthogonal h.mart hij (show Measurable[F i] g from
    measurable_const.mul (hf.mul (h.mart.1 i).measurable)) ha
  apply sub_eq_zero.mp
  erw [← integral_sub hi he]
  have eq := integral_sub hb ha
  simp only [Pi.mul_apply,Pi.sub_apply] at eq
  rw [hz,hy,sub_zero] at eq
  refine Eq.trans (integral_congr_ae ?_) eq
  filter_upwards [] with ω
  simp only [Pi.sub_apply,compensatedSquare,g,C]
  ring

end SheTheorem.Linear.Point
