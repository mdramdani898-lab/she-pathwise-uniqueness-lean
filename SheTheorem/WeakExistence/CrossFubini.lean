module
public import SheTheorem.WeakExistence.MomentLimits

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw
open Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {Y : Ω → FieldPath}

open Moments
variable {b σ : Coefficient} {φ : StateMollifier} {f : CTem} {T : ℝ≥0}
    {β D : ℝ} {C : ℝ≥0}

def cellProbe (D : SpatialCell) (s t : ℝ≥0) :=
  (D.rectangle s t).carrier.indicator (fun _ => (1:ℝ))

theorem density_cross {s t : ℝ≥0} (hst : s ≤ t) (D : SpatialCell) {η : Ω → ℝ}
    (ha : Measurable[F s] η) (hm : MemLp η 2 P) (ψ : SmoothTest)
    (hf : MemLp (zeroExtendField (timeWindow 0 T (testedDiffusion σ (readPath Y) ψ))) 2
      (volume.prod (P.prod volume))) :
    (∫ p, zeroExtendField (timeWindow 0 T (testedDiffusion σ (readPath Y) ψ)) p *
      density s t D η p ∂volume.prod (P.prod volume)) =
    ∫ ω, η ω * cross σ ψ (cellProbe D s t) (Y ω) T ∂P := by
  let r := single hst D ha hm
  have hm' : MemLp (density s t D η) 2 (volume.prod (P.prod volume)) := by
    apply (r.grid.field_memLp r.data).ae_eq
    exact ae_of_all _ fun p => by
      change (∑ _ : Fin 1, (Ioc (s:ℝ) (t:ℝ)).indicator (fun _ =>
        ∑ _ : Fin 1, D.carrier.indicator (fun _ => η p.2.1) p.2.2) p.1) = _
      simp [density]
  let G (p : ℝ × Ω × ℝ) :=
    zeroExtendField (timeWindow 0 T (testedDiffusion σ (readPath Y) ψ)) p * density s t D η p
  have hi : Integrable G (volume.prod (P.prod volume)) := hf.integrable_mul hm'
  have mp := measurePreserving_prodAssoc (volume : Measure ℝ) P (volume : Measure ℝ)
  have hj := (mp.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hi
  refine (mp.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding G).symm.trans
    ((integral_prod _ hj).trans ((integral_prod_symm _ hj.integral_prod_left).trans ?_))
  apply integral_congr_ae
  filter_upwards [] with ω
  unfold cross accum
  rw [← integral_indicator measurableSet_Ioc,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with q
  change (∫ x, G (q,ω,x)) = _
  by_cases hq : q ∈ Ioc (0:ℝ) T
  · rw [indicator_of_mem hq,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    have hqt : q.toNNReal ∈ Ioc 0 T := ⟨Real.toNNReal_pos.mpr hq.1,
      Real.toNNReal_le_iff_le_coe.mpr hq.2⟩
    by_cases h₁ : q ∈ Ioc (s:ℝ) t <;> by_cases h₂ : x ∈ D.carrier <;>
      simp only [G,zeroExtendField,hq.1.le,timeWindow,hqt,
        density,cellProbe,SpatialCell.rectangle,mem_prod, h₁,h₂,indicator,
        testedDiffusion,readPath,tested] <;> simp; ring
  · rw [indicator_of_notMem hq,mul_zero]
    have hn : q.toNNReal ∉ Ioc 0 T := fun hu =>
      hq ⟨Real.toNNReal_pos.mp hu.1,Real.toNNReal_le_iff_le_coe.mp hu.2⟩
    simp only [G,zeroExtendField,timeWindow,hn,ite_false,ite_self,zero_mul,integral_zero]

end SheTheorem.JointLaw
