module
public import SheTheorem.Linear.SmoothField
public import SheTheorem.IntegralLocality

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear.Smooth
open WeightedConvolution

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {H G : SolutionField Ω} {X Y : Bundle P}
  (W : WhiteNoise P F) (ε : ℝ≥0)
  (h : PredictableField F H) (hf : MemLp (zeroExtendField H) 2 (noiseMeasure P))
  (g : PredictableField F G) (gf : MemLp (zeroExtendField G) 2 (noiseMeasure P))

/-- Walsh integral using the spatially smoothed noise on the original probability space.
The smoothing acts on the entire integrand, including any heat kernel. -/
def value : Lp ℝ 2 P := predictableIntegral W (pred ε h) (mem ε h hf)

theorem Reads.dist (hx : Reads H X) (hy : Reads G Y) :
    dist (predictableIntegral W h hf) (predictableIntegral W g gf) = dist X Y := by
  have he : zeroExtendField (H-G) = zeroExtendField H - zeroExtendField G := by
    funext p
    simp only [zeroExtendField,Pi.sub_apply]
    split <;> simp
  have hd : MemLp (zeroExtendField (H-G)) 2 (noiseMeasure P) := he.symm ▸ hf.sub gf
  unfold predictableIntegral
  rw [dist_eq_norm,dist_eq_norm,← map_sub,LinearIsometry.norm_map]
  change ‖hf.toLp _ - gf.toLp _‖ = _
  rw [← MemLp.toLp_sub,← (hx.sub hy).norm hd]
  exact congrArg Norm.norm (MemLp.toLp_congr (hf.sub gf) hd (Eventually.of_forall (congrFun he.symm)))

theorem value_zero : value W 0 h hf = predictableIntegral W h hf := by
  unfold value predictableIntegral
  apply congrArg (closureIntegral W)
  apply Subtype.ext
  exact MemLp.toLp_congr (mem 0 h hf) hf (by rw [field_zero])

theorem value_norm : ‖value W ε h hf‖ ≤ ‖predictableIntegral W h hf‖ := by
  obtain ⟨X,hx⟩ := read_exists h hf
  rw [value,norm_predictableIntegral,norm_predictableIntegral,
    (hx.act ε).norm (mem ε h hf),hx.norm hf]
  exact act_contract ε X

theorem value_dist :
    dist (value W ε h hf) (value W ε g gf) ≤
      dist (predictableIntegral W h hf) (predictableIntegral W g gf) := by
  obtain ⟨X,hx⟩ := read_exists h hf
  obtain ⟨Y,hy⟩ := read_exists g gf
  rw [value,value,Reads.dist W _ _ _ _ (hx.act ε) (hy.act ε),Reads.dist W _ _ _ _ hx hy,
    dist_eq_norm,dist_eq_norm,← map_sub]
  exact act_contract ε _

/-- The fixed-input limit used in (27), with no uniform-in-time assertion. -/
theorem value_limit :
    Tendsto (fun δ => value W δ h hf) (𝓝 0) (𝓝 (predictableIntegral W h hf)) := by
  obtain ⟨X,hx⟩ := read_exists h hf
  rw [tendsto_iff_dist_tendsto_zero]
  apply (tendsto_iff_dist_tendsto_zero.mp (act_limit X)).congr
  exact fun δ => (Reads.dist W _ _ _ _ (hx.act δ) hx).symm

theorem increment {s t : ℝ≥0} (hst : s ≤ t) :
    integralUpTo W (pred ε h) (mem ε h hf) t - integralUpTo W (pred ε h) (mem ε h hf) s =
      value W ε (h.timeWindow s t) (timeWindow_memLp hf s t) := by
  rw [integralUpTo_sub _ _ _ hst]
  unfold value predictableIntegral
  apply congrArg (closureIntegral W)
  apply Subtype.ext
  exact MemLp.toLp_congr (timeWindow_memLp (mem ε h hf) s t)
    (mem ε (h.timeWindow s t) (timeWindow_memLp hf s t)) (by rw [window])

end SheTheorem.Linear.Smooth
