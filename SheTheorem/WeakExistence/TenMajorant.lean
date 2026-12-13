module
public import SheTheorem.WeakExistence.WalshDensity

@[expose] public section
open MeasureTheory Set Filter Topology SheTheorem.Moments
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {H : SolutionField Ω} {θ μ D : ℝ}

def TenBound (P : Measure Ω) (T : ℝ≥0) (θ μ D : ℝ) (H : SolutionField Ω) : Prop :=
  ∀ p : Site T, MemLp (fun ω => H p.1.val ω p.2) 10 P ∧
    weight θ μ p * lpNorm (fun ω => H p.1.val ω p.2) 10 P ≤ D

def major (θ μ D : ℝ) (s : ℝ≥0) (x : ℝ) :=
  D / Real.exp (-θ * s / 2 - μ * |x|)

def powerKernel (q : Site T) (noise : Bool) (z : Plane) :=
  if noise then convolutionKernel q.1.val q.2 z ^ 2 else convolutionKernel q.1.val q.2 z

theorem powerKernel_nn (q : Site T) (noise : Bool) (z : Plane) : 0 ≤ powerKernel q noise z := by
  cases noise
  · exact kernel_nonneg _ _ _
  · exact sq_nonneg _

def kernelBound (q : Site T) (noise : Bool) (θ μ D : ℝ) (z : Plane) :=
  powerKernel q noise z * major θ μ D z.1.toNNReal z.2 ^ 2

theorem major_sq (θ μ D : ℝ) (s : ℝ≥0) (x : ℝ) :
    major θ μ D s x ^ 2 = D^2 * Real.exp (θ*s) * Real.exp (2*μ*|x|) := by
  unfold major
  rw [div_pow,div_eq_mul_inv,← inv_pow,← Real.exp_neg,sq (Real.exp _),mul_assoc,
    ← Real.exp_add,← Real.exp_add]
  ring_nf

theorem major_weight (q : Site T) (θ μ D : ℝ) :
    weight θ μ q ^ 2 * major θ μ D q.1.val q.2 ^ 2 = D^2 := by
  rw [← mul_pow]
  exact congrArg (fun r : ℝ => r^2) (mul_div_cancel₀ D (weight_pos θ μ q).ne')

theorem powerKernel_id (q : Site T) (z : Plane) :
    delayedConvolutionKernel 0 q.1.val q.2 z = convolutionKernel q.1.val q.2 z := by
  by_cases h : 0 < z.1 <;> simp [delayedConvolutionKernel,convolutionKernel,h]

/-- Discounted deterministic density used for both convolutions. -/
theorem kernelBound_estimate (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (q : Site T) (noise : Bool) (hθ : 0 < θ) (hμ : 0 ≤ μ) (D : ℝ) :
    Integrable (kernelBound q noise θ μ D) volume ∧
    weight θ μ q ^ 2 * (∫ z, kernelBound q noise θ μ D z) ≤ cost μ T * D^2 * k θ := by
  let A : SolutionField Ω := fun t _ x => major θ μ D t x
  have hp : PredictableField F A := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => (p.1.1:ℝ)) := (measurable_coe_nnreal_real.comp (predictable_time (F := F))).comp
      (measurable_fst (β := ℝ))
    exact measurable_const.div (Real.continuous_exp.measurable.comp
      (((measurable_const.mul ht).div measurable_const).sub
        (measurable_const.mul (continuous_abs.measurable.comp measurable_snd))))
  have hen : Envelope P T μ (D^2 * Real.exp (θ*T)) A := by
    intro s hs x
    refine ⟨integrable_const (major θ μ D s x ^ 2),?_⟩
    simp only [A,integral_const,probReal_univ,one_smul,major_sq]
    gcongr
  let G (p : Plane × Ω) := kernelBound q noise θ μ D p.1
  have hi : Integrable G (volume.prod P) := by
    cases noise
    · exact (density_estimate hp hen (by positivity) q.1.property q.2).1
    have he : G = heatEnergyDensity A 0 q.1.val q.2 := by
      funext z
      simp only [G,kernelBound,powerKernel,ite_true,heatEnergyDensity,NNReal.coe_zero,
        powerKernel_id,mul_pow,A]
    rw [he]
    exact (heatDomain_of_exponential_secondMoment hp (P := P) (s := 0) (r := q.1.val)
      bot_le q.2 (M := D^2 * Real.exp (θ*T)) (a := 2*μ) (by positivity)
        (fun s hs => hen s (hs.2.le.trans q.1.property))).1
  have hb (p : Site T) : weight θ μ p ^ 2 * (∫ ω, A p.1 ω p.2 ^ 2 ∂P) ≤ D^2 := by
    simp only [A,integral_const,probReal_univ,one_smul,major_weight,le_refl]
  have hh := discount_energy hθ hμ (sq_nonneg D) q noise A hb hi (fun _ _ => rfl)
  rw [integral_prod _ hi] at hh
  simpa only [G,integral_const,probReal_univ,one_smul] using And.intro hi.integral_prod_left hh

omit [IsProbabilityMeasure P] in
theorem TenBound.rows (hb : TenBound P T θ μ D H) (q : Site T) (noise : Bool) (z : Plane) :
    let X ω := powerKernel q noise z * H z.1.toNNReal ω z.2 ^ 2
    MemLp X 5 P ∧ lpNorm X 5 P ≤ kernelBound q noise θ μ D z := by
  by_cases hs : 0 < z.1 ∧ z.1 < (q.1.val:ℝ)
  · have ht : z.1.toNNReal ≤ T :=
      Real.toNNReal_le_iff_le_coe.mpr (hs.2.le.trans q.1.property)
    let p : Site T := (⟨z.1.toNNReal,ht⟩,z.2)
    have hx := hb p
    obtain ⟨hy,he⟩ := square_ten hx.1
    refine ⟨hy.const_mul _,?_⟩
    rw [norm_scale,abs_of_nonneg (powerKernel_nn ..),he]
    apply mul_le_mul_of_nonneg_left _ (powerKernel_nn ..)
    exact pow_le_pow_left₀ lpNorm_nonneg ((le_div_iff₀' (weight_pos θ μ p)).mpr hx.2) 2
  have he : powerKernel q noise z = 0 := by cases noise <;> simp [powerKernel,convolutionKernel,hs]
  simp [kernelBound,he]


theorem TenBound.noise [F.IsRightContinuous] [F.IsComplete P] (hb : TenBound P T θ μ D H)
    (hθ : 0 < θ) (hμ : 0 ≤ μ) (q : Site T) (W : WhiteNoise P F) (hp : PredictableField F H)
    (hd : HeatDomain P H 0 q.1.val q.2) :
    let Y := (stochasticConvolution W hp hd : Ω → ℝ)
    MemLp Y 10 P ∧ (weight θ μ q * lpNorm Y 10 P)^2 ≤
      walshCost * (cost μ T * D^2 * k θ) := by
  obtain ⟨hi,hle⟩ := kernelBound_estimate P F q true hθ hμ D
  have he (z : Plane) (ω) : heatEnergyDensity H 0 q.1.val q.2 (z,ω) =
      powerKernel q true z * H z.1.toNNReal ω z.2 ^ 2 := by
    simp [heatEnergyDensity,powerKernel,powerKernel_id,mul_pow]
  have hv := walsh_density W (hp.heatIntegrand 0 q.1.val q.2) ((heatDomain_iff_memLp hp).mp hd)
    (heat_window q.1.property _) hd (fun z ω => by rw [he,heat_row,mul_pow]; rfl)
    hi (fun z => by simp only [he]; exact hb.rows q true z)
  refine ⟨hv.1,?_⟩
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hv.2 (sq_nonneg _)).trans
    ((mul_left_comm ..).le.trans (mul_le_mul_of_nonneg_left hle walshCost_pos.le))

theorem TenBound.drift (hb : TenBound P T θ μ D H)
    (hθ : 0 < θ) (hμ : 0 ≤ μ) (q : Site T) (hp : PredictableField F H)
    (hd : Integrable (density q.1.val q.2 H) (volume.prod P)) :
    let Y := driftValue q.1.val q.2 H
    MemLp Y 10 P ∧ (weight θ μ q * lpNorm Y 10 P)^2 ≤
      T * (cost μ T * D^2 * k θ) := by
  obtain ⟨hi,hle⟩ := kernelBound_estimate P F q false hθ hμ D
  obtain ⟨hy,hh⟩ := minkowski_five hd
    (fun _ => mul_nonneg (kernel_nonneg ..) (sq_nonneg _)) hi (hb.rows q false)
  let Y := driftValue q.1.val q.2 H
  let A ω := ∫ z, density q.1.val q.2 H (z,ω)
  have hm : AEStronglyMeasurable Y P :=
    (measurable_integrand hp _ _).aestronglyMeasurable.integral_prod_right'
  have he : ∀ᵐ ω ∂P, ‖Y ω ^ 2‖ ≤ (T:ℝ) * A ω := by
    filter_upwards [hd.prod_left_ae] with ω hw
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (drift_jensen hp hw).2.trans (mul_le_mul_of_nonneg_right q.1.property
      (integral_nonneg fun _ => mul_nonneg (kernel_nonneg ..) (sq_nonneg _)))
  have hu := hy.const_mul (T:ℝ)
  have hx := of_square_five hm (hu.mono' (hm.pow 2) he)
  have hc : lpNorm (fun ω => Y ω ^ 2) 5 P ≤ lpNorm (fun ω => (T:ℝ)*A ω) 5 P := by
    rw [← toReal_eLpNorm,← toReal_eLpNorm]
    exact ENNReal.toReal_mono hu.ne (eLpNorm_mono_ae_real (hm.pow 2) he)
  rw [norm_scale,abs_of_nonneg (NNReal.coe_nonneg T),(square_ten hx).2] at hc
  refine ⟨hx,?_⟩
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans hle)
    T.property

end SheTheorem.Picard
