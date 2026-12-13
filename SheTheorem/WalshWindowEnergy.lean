module
public import SheTheorem.LocalIntegral

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ → ℝ} {s t : ℝ≥0}

/-- Nonnegative path energy on (s,t], with no integrability convention. -/
def windowEnergy (H : ℝ≥0 → Ω → ℝ → ℝ) (s t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ u in Ioc (s:ℝ) t, spatialEnergy H ω u

def realEnergy (H : ℝ≥0 → Ω → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (pathEnergy H t ω).toReal

@[simp] theorem realEnergy_zero (H : ℝ≥0 → Ω → ℝ → ℝ) : realEnergy H 0 = 0 := by
  funext ω; simp [realEnergy,pathEnergy]

theorem pathEnergy_split (H : ℝ≥0 → Ω → ℝ → ℝ) (hst : s ≤ t) (ω : Ω) :
    pathEnergy H t ω = pathEnergy H s ω + windowEnergy H s t ω := by
  unfold pathEnergy windowEnergy
  rw [← Ioc_union_Ioc_eq_Ioc s.property (show (s:ℝ) ≤ t from hst)]
  exact lintegral_union measurableSet_Ioc (disjoint_left.mpr fun _ ha hb => hb.1.not_ge ha.2)

theorem windowEnergy_as_total (H : ℝ≥0 → Ω → ℝ → ℝ) (s t : ℝ≥0) (ω : Ω) :
    (∫⁻ u : ℝ, ∫⁻ x : ℝ, ‖zeroExtendField (timeWindow s t H) (u,ω,x) ^ 2‖ₑ) =
      windowEnergy H s t ω := by
  rw [windowEnergy,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro u
  have he : u.toNNReal ∈ Ioc s t ↔ u ∈ Ioc (s:ℝ) (t:ℝ) := by
    simp only [mem_Ioc,Real.lt_toNNReal_iff_coe_lt, Real.toNNReal_le_iff_le_coe]
  by_cases hu : u ∈ Ioc (s:ℝ) (t:ℝ)
  · have hp := s.property.trans hu.1.le
    simp [zeroExtendField,timeWindow,he,hu,hp,spatialEnergy]
  · simp [zeroExtendField,timeWindow,he,hu]

theorem PredictableField.windowEnergy_eq [SFinite P] (h : PredictableField F H) (s t : ℝ≥0) :
    (∫⁻ ω, windowEnergy H s t ω ∂P) =
      ∫⁻ p, ‖zeroExtendField (SheTheorem.timeWindow s t H) p ^ 2‖ₑ ∂volume.prod (P.prod volume) := by
  rw [(h.timeWindow s t).totalEnergy_eq]
  exact lintegral_congr (fun ω => (windowEnergy_as_total H s t ω).symm)

theorem PredictableField.measurable_realEnergy (h : PredictableField F H) (t : ℝ≥0) :
    Measurable[F t] (realEnergy H t) :=
  (h.measurable_pathEnergy t).ennreal_toReal

variable [IsProbabilityMeasure P]
variable (h : PredictableField F H)
    (hf : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume)))

include h hf in
theorem pathEnergy_finite (t : ℝ≥0) : (∫⁻ ω, pathEnergy H t ω ∂P) ≠ ∞ := by
  change (∫⁻ ω, windowEnergy H 0 t ω ∂P) ≠ ∞
  rw [h.windowEnergy_eq]
  have hi := timeWindow_memLp hf 0 t
  have hs := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi
  exact (hasFiniteIntegral_iff_eNorm.mp hs.hasFiniteIntegral).ne

include h hf in
theorem integrable_realEnergy (t : ℝ≥0) : Integrable (realEnergy H t) P :=
  integrable_toReal_of_lintegral_ne_top
    ((h.measurable_pathEnergy t).mono (F.le t) le_rfl).aemeasurable (pathEnergy_finite h hf t)

include h hf in
theorem setIntegral_realEnergy_sub (hst : s ≤ t) (A : Set Ω) :
    (∫ ω in A, realEnergy H t ω ∂P) - (∫ ω in A, realEnergy H s ω ∂P) =
      (∫⁻ ω in A, windowEnergy H s t ω ∂P).toReal := by
  have hfin (r) : (∫⁻ ω in A, pathEnergy H r ω ∂P) ≠ ∞ :=
    ne_top_of_le_ne_top (pathEnergy_finite h hf r) (setLIntegral_le_lintegral _ _)
  have hm (r) : Measurable (pathEnergy H r) := (h.measurable_pathEnergy r).mono (F.le r) le_rfl
  have he (r) : (∫ ω in A, realEnergy H r ω ∂P) =
      (∫⁻ ω in A, pathEnergy H r ω ∂P).toReal :=
    integral_toReal (hm r).aemeasurable (ae_lt_top (hm r) (hfin r))
  have hadd : (∫⁻ ω in A, pathEnergy H t ω ∂P) =
      (∫⁻ ω in A, pathEnergy H s ω ∂P) + (∫⁻ ω in A, windowEnergy H s t ω ∂P) := by
    rw [← lintegral_add_left (hm s)]
    exact lintegral_congr (pathEnergy_split H hst)
  have hw := hfin t
  rw [hadd,ENNReal.add_ne_top] at hw
  rw [he,he,hadd,ENNReal.toReal_add hw.1 hw.2,add_sub_cancel_left]

private theorem integral_sq_L2 {α : Type*} [MeasurableSpace α] {ν : Measure α} (X : Lp ℝ 2 ν) :
    (∫ x, X x ^ 2 ∂ν) = ‖X‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]; simp [sq]

private theorem norm_sq_L2_energy {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (X : Lp ℝ 2 ν) : ‖X‖^2 = (∫⁻ x, ‖X x ^ 2‖ₑ ∂ν).toReal := by
  rw [← integral_sq_L2,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
    ((Lp.memLp X).aestronglyMeasurable.pow 2)]
  simp only [Real.eNorm_eq_ofReal (sq_nonneg _)]

/-- Conditional isometry tested on any past event, on the full predictable
domain. The identity holds for any fixed-time version of the integral. -/
theorem setIntegral_sq_increment (W : WhiteNoise P F)
    {X : ℝ≥0 → Ω → ℝ} (hX : ∀ u, X u =ᵐ[P] (integralUpTo W h hf u : Ω → ℝ))
    (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[F s] A) :
    (∫ ω in A, (X t ω - X s ω)^2 ∂P) =
      (∫ ω in A, realEnergy H t ω ∂P) - (∫ ω in A, realEnergy H s ω ∂P) := by
  obtain ⟨x,hx,hy⟩ := integralUpTo_event W h hf hst hA
  let B := {p : ℝ × Ω × ℝ | p.2.1 ∈ A}
  have hB : MeasurableSet B := measurable_snd.fst (F.le s _ hA)
  have hp : volume.prod ((P.restrict A).prod (volume : Measure ℝ)) =
      ((volume : Measure ℝ).prod (P.prod volume)).restrict B := by
    have he : B = univ ×ˢ (A ×ˢ univ) := by ext z; simp [B]
    rw [he, ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_prod_eq_prod_univ]
  rw [setIntegral_realEnergy_sub h hf hst, h.windowEnergy_eq, hp,
    ← lintegral_indicator hB, ← integral_indicator (F.le s _ hA)]
  calc
    _ = ∫ ω, closureIntegral W x ω ^ 2 ∂P := by
      apply integral_congr_ae
      filter_upwards [hy,hX t,hX s] with ω e et es
      by_cases ha : ω ∈ A <;> simp [ha,e,et,es]
    _ = ‖x.val‖ ^ 2 := by rw [integral_sq_L2, LinearIsometry.norm_map]; rfl
    _ = _ := by
      rw [norm_sq_L2_energy]
      apply congrArg ENNReal.toReal
      apply lintegral_congr_ae
      filter_upwards [hx] with z e
      by_cases ha : z.2.1 ∈ A <;> simp [B,e,ha]

end SheTheorem
