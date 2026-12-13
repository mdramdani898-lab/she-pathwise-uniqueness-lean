module
public import SheTheorem.Linear.PositiveFubini

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear.Ito
open WeightedConvolution HilbertIntegral Point

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a : ℝ} {δ ε : ℝ≥0}
    {D : Data P F s t a} {Y : Trial P F s t a} {W : WhiteNoise P F}


def penalty (Y : Trial P F s t a) (q : ℝ) :=
  ∫ z, ψ (Function.uncurry (Y.field q.toNNReal) z) ∂P.prod (spatialMeasure a)

theorem penalty_integral (Y : Trial P F s t a) (ha : 0 < a) (hr : r ≤ t) :
    Integrable (penalty Y) (clock s r) ∧
    (∫ z, ψ (Function.uncurry (rows Y.field) z) ∂joint P a s r) =
      ∫ q, penalty Y q ∂clock s r := by
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial ha
  let g (p : ℝ × Ω × ℝ) := ψ (Y.field p.1.toNNReal p.2.1 p.2.2)
  let mp := measurePreserving_prodAssoc (clock s r) P (spatialMeasure a)
  have hi := ψ_int ((rows_mem Y ha hr).integrable (by norm_num))
  have hg : Integrable g (base P a s r) :=
    (mp.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mp hi
  refine ⟨hg.integral_prod_left,?_⟩
  exact (mp.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding g).trans (integral_prod _ hg)

variable [F.IsComplete P] [F.IsRightContinuous]

/-- At fixed noise smoothing ε, remove only the spatial smoothing of the state.
A subsequence suffices since the final inequality has no smoothing parameter. -/
theorem estimate (hp : D.Nonnegative) (W : WhiteNoise P F) (he : 0 < ε)
    (hr : r ∈ Ioc s t) :
    let Z := Smooth.solution W ε D
    penalty Z r ≤ (a^2/2 + factor D ε) * ∫ q, penalty Z q ∂clock s r := by
  intro Z
  let : IsFiniteMeasure (spatialMeasure a) := finite_spatial D.positive
  have hy := rows_mem Z D.positive hr.2
  have hm := rows_m Z.pred
  obtain ⟨d,_,hd,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ≥0)
  have hs := (avg_limit D.positive hm hy).comp ht
  have hi := (tendstoInMeasure_of_tendsto_Lp hs).congr
    (fun n => (avg_mem D.positive hm hy (d n)).coeFn_toLp) hy.coeFn_toLp
  obtain ⟨k,hk,hz⟩ := hi.exists_seq_tendsto_ae
  let u := d ∘ k
  have hu : Tendsto u atTop (𝓝 0) := ht.comp hk.tendsto_atTop
  have hj := correction_limit D Z he hr.2 hu hz
  have hp₁ := ψ_limit hy (fun n => avg_mem D.positive hm hy (u n))
    ((avg_limit D.positive hm hy).comp hu)
  have hm' := at_m Z.pred r
  have hy' := at_mem Z hr
  have hp₂ := ψ_limit hy' (fun n => avg_mem D.positive hm' hy' (u n))
    ((avg_limit D.positive hm' hy').comp hu)
  rw [penalty,Real.toNNReal_coe,← (penalty_integral Z D.positive hr.2).2,add_mul]
  refine le_trans (le_of_tendsto_of_tendsto hp₂
    ((hp₁.const_mul (a^2/2)).add (hj.const_mul (1/2))) ?_)
    (add_le_add le_rfl (c₀_le D Z he hr.2))
  filter_upwards [] with n
  have hd' : (0:ℝ) < (u n:ℝ) := hd (k n)
  exact (weighted_identity hp W he hd' hr).trans_le
    (add_le_add (drift_le hp Z hr.2 hd') le_rfl)

end SheTheorem.Linear.Ito
