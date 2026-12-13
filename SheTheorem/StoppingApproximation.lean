module

public import SheTheorem.StoppedField

@[expose] public section
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 m}
variable {H : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}

/-- Round a stopping time upwards to the first admissible point among the first
n elements of a dense clock, taking infinity if no such point is available. -/
def upperStop (τ : Ω → WithTop ℝ≥0) : ℕ → Ω → WithTop ℝ≥0
  | 0 => fun _ => ⊤
  | n+1 => fun ω => min (upperStop τ n ω)
      (if τ ω ≤ (denseSeq ℝ≥0 n : WithTop ℝ≥0) then ↑(denseSeq ℝ≥0 n) else ⊤)

theorem upperStop_isStoppingTime (hτ : IsStoppingTime F τ) (n : ℕ) :
    IsStoppingTime F (upperStop τ n) := by
  induction n with
  | zero => intro t; simp [upperStop]
  | succ n ih =>
    apply ih.min
    intro t
    let q := denseSeq ℝ≥0 n
    by_cases ht : q ≤ t
    · convert F.mono ht _ (hτ q) using 1
      ext ω
      simp only [mem_ofPred_eq]
      split_ifs <;> simp_all [q]
      · exact WithTop.coe_le_coe.mpr ht
      · exact (WithTop.coe_lt_top t).not_ge
    · let : MeasurableSpace Ω := F t
      convert (MeasurableSet.empty : MeasurableSet[F t] (∅ : Set Ω)) using 1
      ext ω
      simp only [mem_ofPred_eq]
      split_ifs <;> simp_all [q]
      · exact (WithTop.coe_lt_coe.mpr ht).not_ge
      · exact (WithTop.coe_lt_top t).not_ge

theorem upperStop_finite (τ : Ω → WithTop ℝ≥0) (n : ℕ) :
    (range (upperStop τ n)).Finite := by
  induction n with
  | zero => exact (finite_singleton ⊤).subset (by rintro _ ⟨ω,rfl⟩; rfl)
  | succ n ih =>
    apply (ih.insert (denseSeq ℝ≥0 n : WithTop ℝ≥0)).subset
    rintro _ ⟨ω,rfl⟩
    rw [upperStop]
    dsimp only
    split_ifs
    · rcases min_choice (upperStop τ n ω) (denseSeq ℝ≥0 n : WithTop ℝ≥0) with he|he
      · exact Or.inr ⟨ω,he.symm⟩
      · exact Or.inl he
    · rw [min_eq_left le_top]
      exact Or.inr ⟨ω,rfl⟩

theorem upperStop_ge (τ : Ω → WithTop ℝ≥0) (n : ℕ) : τ ≤ upperStop τ n := by
  intro ω
  induction n with
  | zero => exact le_top
  | succ n ih =>
    rw [upperStop]
    exact le_min ih (by split <;> first | assumption | exact le_top)

theorem upperStop_antitone (τ : Ω → WithTop ℝ≥0) : Antitone (upperStop τ) :=
  antitone_nat_of_succ_le fun _ _ => min_le_left _ _

theorem upperStop_tendsto (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    Tendsto (fun n => upperStop τ n ω) atTop (𝓝 (τ ω)) := by
  refine tendsto_order.mpr ⟨fun _ h => .of_forall fun n => h.trans_le (upperStop_ge τ n ω),?_⟩
  intro u hu
  obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp (hu.trans_le le_top).ne
  have hx : ∃ b : ℝ≥0, a < b ∧ (b : WithTop ℝ≥0) ≤ u := by
    by_cases ht : u = ⊤
    · obtain ⟨b,hb⟩ := exists_gt a
      exact ⟨b,hb,ht.symm ▸ le_top⟩
    · obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp ht
      exact ⟨b,WithTop.coe_lt_coe.mp (ha.trans_lt (hu.trans_eq hb.symm)),hb.le⟩
  obtain ⟨b,hb,hb'⟩ := hx
  have hd : Dense (range (denseSeq ℝ≥0)) := denseRange_denseSeq _
  obtain ⟨_,⟨i,rfl⟩,hi,hj⟩ := hd.exists_between hb
  filter_upwards [eventually_ge_atTop (i+1)] with n hn
  apply lt_of_le_of_lt (upperStop_antitone τ hn ω)
  rw [upperStop]
  apply lt_of_le_of_lt (min_le_right ..)
  split
  · exact (WithTop.coe_lt_coe.mpr hj).trans_le hb'
  · exact absurd (ha.symm.le.trans (WithTop.coe_le_coe.mpr hi.le)) (by assumption)

/-- A deterministic cut of a stopped field is exactly a cut at the minimum. -/
theorem timeWindow_stopField (t : ℝ≥0) :
    timeWindow 0 t (stopField τ H) = stopField (fun ω => min (τ ω) ↑t) H := by
  funext q ω x
  simp only [timeWindow,stopField,mem_Ioc]
  split_ifs <;> simp_all only [le_min_iff,WithTop.coe_le_coe] <;> grind

variable [IsProbabilityMeasure P] (W : WhiteNoise P F) (h : PredictableField F H)
variable (hf : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume)))

theorem integralUpTo_stopField (hτ : IsStoppingTime F τ) (t : ℝ≥0) :
    integralUpTo W (h.stopField hτ) (stopField_memLp hτ hf) t =
      predictableIntegral W (h.stopField (hτ.min_const t)) (stopField_memLp (hτ.min_const t) hf) := by
  unfold integralUpTo
  congr 1
  exact timeWindow_stopField t

omit [IsProbabilityMeasure P] in
/-- From above, even the endpoint of the random interval stabilizes pointwise.
In particular, no null-set argument involving the graph of a random time is needed. -/
theorem tendsto_stopped_field {σ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime F τ) (hσ : ∀ n, IsStoppingTime F (σ n))
    (hle : ∀ n, τ ≤ σ n) (hl : ∀ ω, Tendsto (fun n => σ n ω) atTop (𝓝 (τ ω))) :
    Tendsto (fun n => (stopField_memLp (hσ n) hf).toLp _) atTop
      (𝓝 ((stopField_memLp hτ hf).toLp _)) := by
  let f := zeroExtendField H
  let g := zeroExtendField (stopField τ H)
  let u (n : ℕ) := zeroExtendField (stopField (σ n) H)
  let μ := (volume : Measure ℝ).prod (P.prod (volume : Measure ℝ))
  have hg : MemLp g 2 μ := stopField_memLp hτ hf
  have hu (n) : MemLp (u n) 2 μ := stopField_memLp (hσ n) hf
  have hi := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf
  have hs : Tendsto (fun n => ∫ p, (u n p - g p)^2 ∂μ) atTop (𝓝 0) := by
    convert tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0 : ℝ))
      (F := fun n p => (u n p - g p)^2) (fun p => f p ^ 2)
      (fun n => (((hu n).sub hg).aestronglyMeasurable.pow 2)) hi ?_ ?_ using 1 <;> try simp
    · intro n
      filter_upwards [] with p
      simp only [u,g,f,zeroExtendField,stopField]
      split_ifs <;> simp [sq_nonneg]
    · filter_upwards [] with p
      apply tendsto_const_nhds.congr'
      by_cases hp : (p.1.toNNReal : WithTop ℝ≥0) ≤ τ p.2.1
      · filter_upwards [] with n
        have hn := hp.trans (hle n p.2.1)
        simp only [u,g,zeroExtendField,stopField]
        split_ifs <;> first | solve | simp | grind
      · filter_upwards [(hl p.2.1).eventually (gt_mem_nhds (lt_of_not_ge hp))] with n hn
        change σ n p.2.1 < (p.1.toNNReal : WithTop ℝ≥0) at hn
        simp only [u,g,zeroExtendField,stopField]
        split_ifs <;> first | solve | simp | grind
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs' := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  simp only [Real.sqrt_zero] at hs'
  apply hs'.congr
  intro n
  have he : ‖(hu n).toLp _ - hg.toLp _‖ ^ 2 = ∫ p, (u n p - g p)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← MemLp.toLp_sub]
    apply integral_congr_ae
    filter_upwards [((hu n).sub hg).coeFn_toLp] with p hp
    simp [hp,sq]
  change √(∫ p, (u n p - g p)^2 ∂μ) = _
  rw [← he,Real.sqrt_sq (norm_nonneg _)]

theorem tendsto_predictableIntegral_stopField {σ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime F τ) (hσ : ∀ n, IsStoppingTime F (σ n))
    (hle : ∀ n, τ ≤ σ n) (hl : ∀ ω, Tendsto (fun n => σ n ω) atTop (𝓝 (τ ω))) :
    Tendsto (fun n => predictableIntegral W (h.stopField (hσ n)) (stopField_memLp (hσ n) hf))
      atTop (𝓝 (predictableIntegral W (h.stopField hτ) (stopField_memLp hτ hf))) := by
  let L (ρ : Ω → WithTop ℝ≥0) (hρ : IsStoppingTime F ρ) :
      (elementarySubspace P F).topologicalClosure :=
    ⟨_,(h.stopField hρ).mem_closure (stopField_memLp hρ hf)⟩
  have hc : Tendsto (fun n => L _ (hσ n)) atTop (𝓝 (L _ hτ)) :=
    tendsto_subtype_rng.mpr (tendsto_stopped_field hf hτ hσ hle hl)
  exact (closureIntegral W).continuous.continuousAt.tendsto.comp hc

/-- Finite-range stops give L² convergence at every deterministic horizon. -/
theorem integralUpTo_upperStop_tendsto (hτ : IsStoppingTime F τ) (t : ℝ≥0) :
    Tendsto (fun n => integralUpTo W (h.stopField (upperStop_isStoppingTime hτ n))
      (stopField_memLp (upperStop_isStoppingTime hτ n) hf) t) atTop
      (𝓝 (integralUpTo W (h.stopField hτ) (stopField_memLp hτ hf) t)) := by
  rw [integralUpTo_stopField W h hf hτ t]
  apply Filter.Tendsto.congr' _ (tendsto_predictableIntegral_stopField W h hf (hτ.min_const t)
    (fun n => (upperStop_isStoppingTime hτ n).min_const t)
    (fun n ω => min_le_min (upperStop_ge τ n ω) le_rfl)
    (fun ω => (upperStop_tendsto τ ω).min tendsto_const_nhds))
  exact .of_forall fun n => (integralUpTo_stopField W h hf (upperStop_isStoppingTime hτ n) t).symm

end SheTheorem
