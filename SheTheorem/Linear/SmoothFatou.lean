module
public import SheTheorem.Linear.SmoothSolution

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear.Smooth

/-- Reverse Fatou with a vanishing error at each fixed observation time.
The kernel mass bound is uniform. The error need not vanish uniformly. -/
theorem reverse_fatou {ι : Type*} {u : ℕ → ι → ℝ≥0∞}
    (C : ℝ≥0∞) (hc : C ≠ ∞) (hu : ∀ n i, u n i ≤ C)
    (h : ∀ i, ∃ (μ : Measure ℝ) (k : ℝ → ℝ≥0∞) (j : ℝ → ι)
        (f : ℕ → ℝ → ℝ≥0∞) (e : ℕ → ℝ≥0∞),
      (∫⁻ q, k q ∂μ) ≤ ENNReal.ofReal (1/4) ∧
      (∀ q, k q ≠ ∞) ∧ (∀ n, Measurable (f n)) ∧
      (∀ᵐ q ∂μ, ∀ n, f n q = k q * u n (j q)) ∧
      Tendsto e atTop (𝓝 0) ∧
      ∀ n, u n i ≤ (∫⁻ q, f n q ∂μ) + e n) :
    ∀ i, Tendsto (fun n => u n i) atTop (𝓝 0) := by
  let d (i : ι) := limsup (fun n => u n i) atTop
  let M := ⨆ i, d i
  have hd (i) : d i ≤ C := limsup_le_of_le (h := Eventually.of_forall fun n => hu n i)
  have hm : M ≠ ∞ := ne_top_of_le_ne_top hc (iSup_le hd)
  have hb : M ≤ ENNReal.ofReal (1/4) * M := by
    refine iSup_le fun i => ?_
    obtain ⟨μ,k,j,f,e,hk,ht,hf,hg,he,hb⟩ := h i
    have hk' := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk
    have hw : (∫⁻ q, k q * C ∂μ) ≠ ∞ := by
      rw [lintegral_mul_const' _ _ hc]
      exact ENNReal.mul_ne_top hk' hc
    have hp (n) : f n ≤ᵐ[μ] fun q => k q * C := by
      filter_upwards [hg] with q hq
      rw [hq]
      exact mul_le_mul_right (hu _ _) _
    have hL : d i ≤ limsup ((fun n => ∫⁻ q, f n q ∂μ) + e) atTop :=
      limsup_le_limsup (Eventually.of_forall hb)
    rw [ENNReal.limsup_add_of_right_tendsto_zero he] at hL
    refine (hL.trans (limsup_lintegral_le _ hf hp hw)).trans ?_
    have hkm : (∫⁻ q, k q * M ∂μ) ≤ ENNReal.ofReal (1/4) * M := by
      rw [lintegral_mul_const' _ _ hm]
      exact mul_le_mul_left hk _
    refine le_trans (lintegral_mono_ae ?_) hkm
    filter_upwards [hg] with q hq
    have hv := ENNReal.limsup_mul_le' (f := atTop) (u := fun _ : ℕ => k q)
      (v := fun n => u n (j q)) (.inr (ne_top_of_le_ne_top hc (hd _)))
        (.inl (by rw [limsup_const]; exact ht q))
    rw [limsup_const] at hv
    simp only [hq]
    exact hv.trans (mul_le_mul_right (le_iSup d (j q)) _)
  have hzero : M = 0 := by
    have hl := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm) hb
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/4)] at hl
    exact (ENNReal.toReal_eq_zero_iff _).mp (by linarith [ENNReal.toReal_nonneg (a := M)]) |>.resolve_right hm
  intro i
  apply tendsto_of_le_liminf_of_limsup_le bot_le
  exact (le_iSup d i).trans hzero.le

end SheTheorem.Linear.Smooth
