module
public import SheTheorem.WeightedWalsh
public import SheTheorem.WeightedStoppedConvolution

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.WeightedConvolution
open HilbertIntegral

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : ℝ} {s d r : ℝ≥0} {B : SolutionField Ω}

omit [IsProbabilityMeasure P] in
theorem FiniteInput.tail (hi : FiniteInput P B s r a) (hs : s ≤ d) :
    FiniteInput P B d r a :=
  ne_top_of_le_ne_top hi (lintegral_mono_set (Ioo_subset_Ioo (show (s:ℝ) ≤ d from hs) le_rfl))

/-- Old input window (s,d] with terminal heat lag r-q. -/
def pastRows (B : SolutionField Ω) (s d r : ℝ≥0) (z : ℝ × Ω × ℝ) (x : ℝ) :=
  if z.1 ∈ Ioc (s:ℝ) (d:ℝ) then
    heatKernel ((r:ℝ)-z.1) (x-z.2.2) * zeroExtendField B z else 0

omit m in
theorem heatRows_ite (B : SolutionField Ω) (s r : ℝ≥0) (z : ℝ × Ω × ℝ) (x : ℝ) :
    heatRows B s r z x = if (s:ℝ) < z.1 then
      heatKernel ((r:ℝ)-z.1) (x-z.2.2) * zeroExtendField B z else 0 := by
  rw [heatRows_eq]
  by_cases hs : (s:ℝ) < z.1
  · have hp := s.property.trans_lt hs
    by_cases hr : z.1 < (r:ℝ)
    · simp [delayedConvolutionKernel,convolutionKernel,hs,hp,hr]
    · simp [delayedConvolutionKernel,convolutionKernel,hs,hr,heatKernel,sub_pos]
  · simp [delayedConvolutionKernel,hs]

omit m in
theorem compose_heatRows (hdr : d ≤ r) (B : SolutionField Ω) (s : ℝ≥0)
    (z : ℝ × Ω × ℝ) (hz : z.1 ≠ (d:ℝ)) (x : ℝ) :
    heatAverage (heatRows B s d z) ((r:ℝ)-d) x = pastRows B s d r z x := by
  by_cases hq : z.1 ∈ Ioc (s:ℝ) (d:ℝ)
  · have h₁ : 0 < (d:ℝ) - z.1 := sub_pos.mpr (lt_of_le_of_ne hq.2 hz)
    rw [pastRows,ite_eq_left hq]
    rcases hdr.eq_or_lt with e|h
    · subst r
      rw [sub_self,heatAverage_zero,heatRows_ite,ite_eq_left hq.1]
    have h₂ := sub_pos.mpr (show (d:ℝ) < r from h)
    rw [heatAverage_eq_sub _ h₂]
    simp only [heatRows_ite,ite_eq_left hq.1,← mul_assoc,integral_mul_const,
      integral_heatKernel_mul_heatKernel h₂ h₁, sub_add_sub_cancel]
  · have he : heatRows B s d z = fun _ => 0 := by
      funext y
      rw [heatRows_ite]
      split
      · next hs =>
          have hd : ¬0 < (d:ℝ)-z.1 := fun h => hq ⟨hs,(sub_pos.mp h).le⟩
          simp [heatKernel,hd]
      · rfl
    simp [he,heatAverage,pastRows,hq]

omit m in
theorem split_rows (B : SolutionField Ω) (hs : s ≤ d) (r : ℝ≥0) (z : ℝ × Ω × ℝ) (x : ℝ) :
    heatRows B s r z x = pastRows B s d r z x + heatRows B d r z x := by
  by_cases hd : (d:ℝ) < z.1
  · have ht := lt_of_le_of_lt (show (s:ℝ) ≤ d from hs) hd
    simp [heatRows_ite,pastRows,hd,ht,hd.not_ge]
  · simp [heatRows_ite,pastRows,hd,le_of_not_gt hd]

variable (W : WhiteNoise P F) (h : PredictableField F B) (ha : 0 ≤ a)
    (hdr : d ≤ r) (hi : FiniteInput P B s d a)

/-- The transformed input really has the composite kernel, including the
zero-lag case. Only the deterministic time slice d needs to be discarded. -/
theorem transformed_rows :
    ∀ᵐ z ∂noiseMeasure P,
      ((transform (Scalar P F) (heatOp ha (sub_nonneg.mpr (show (d:ℝ) ≤ r from hdr)))
        (heatInput W h ha hi)).val z : ℝ → ℝ) =ᵐ[spatialMeasure a] pastRows B s d r z := by
  let A := heatOp ha (sub_nonneg.mpr (show (d:ℝ) ≤ r from hdr))
  let K := heatInput W h ha hi
  have hn : ∀ᵐ z ∂noiseMeasure P, z.1 ≠ (d:ℝ) := by
    have he : ∀ᵐ z ∂noiseMeasure P, z ∉ ({(d:ℝ)} ×ˢ (univ : Set (Ω × ℝ))) := by
      rw [ae_iff]; simpa only [not_not,Set.ofPred_mem_eq] using fieldMeasure_timeSlice P d
    simpa using he
  filter_upwards [hn,(heatInput_rows W h ha hi).agrees,A.coeFn_compLp K.val] with z hz hk he
  change (A.compLp K.val z : ℝ → ℝ) =ᵐ[spatialMeasure a] _
  rw [he]
  exact (heatOp_row ha _ _ hk).trans (Eventually.of_forall (compose_heatRows hdr B s z hz))

/-- The old-window identity in the proof of Lemma 2.7, with the actual
integral of the explicitly specified past kernel. -/
theorem past_integral :
    ∃ L : Kernel P F a,
      (∀ᵐ z ∂noiseMeasure P, (L.val z : ℝ → ℝ) =ᵐ[spatialMeasure a] pastRows B s d r z) ∧
      (heatOp ha (sub_nonneg.mpr (show (d:ℝ) ≤ r from hdr))).compLpL 2 P
        (convolution W h ha hi) = walsh W a L :=
  ⟨_,transformed_rows W h ha hdr hi,walsh_commutes W _ _⟩

theorem heatInput_split (hs : s ≤ d) (hr : FiniteInput P B s r a) :
    heatInput W h ha hr =
      transform (Scalar P F) (heatOp ha (sub_nonneg.mpr (show (d:ℝ) ≤ r from hdr)))
        (heatInput W h ha hi) + heatInput W h ha (hr.tail hs) := by
  let L := transform (Scalar P F) (heatOp ha (sub_nonneg.mpr (show (d:ℝ) ≤ r from hdr)))
    (heatInput W h ha hi)
  let K := heatInput W h ha (hr.tail hs)
  apply Subtype.ext
  change (heatInput W h ha hr).val = L.val + K.val
  apply Lp.ext
  filter_upwards [(heatInput_rows W h ha hr).agrees,transformed_rows W h ha hdr hi,
    (heatInput_rows W h ha (hr.tail hs)).agrees,Lp.coeFn_add L.val K.val] with z hx hy hz he
  rw [he,Pi.add_apply]
  apply Lp.ext
  filter_upwards [hx,hy,hz,Lp.coeFn_add (L.val z) (K.val z)] with x hx' hy' hz' he'
  rw [he',Pi.add_apply,hx']
  exact (split_rows B hs r z x).trans (congrArg₂ (· + ·) hy'.symm hz'.symm)

/-- Restart of the stochastic term in L²(P;Hρ), for each fixed s ≤ d ≤ r.
Only (7) at the two original terminal times is required. -/
theorem convolution_restart (hs : s ≤ d) (hr : FiniteInput P B s r a) :
    convolution W h ha hr =
      (heatOp ha (sub_nonneg.mpr (show (d:ℝ) ≤ r from hdr))).compLpL 2 P
        (convolution W h ha hi) + convolution W h ha (hr.tail hs) := by
  unfold convolution
  rw [heatInput_split W h ha hdr hi hs hr,map_add,walsh_commutes]
  rfl

end SheTheorem.WeightedConvolution
