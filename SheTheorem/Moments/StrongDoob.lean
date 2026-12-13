module
public import SheTheorem.Moments.DoobGrid

@[expose] public section
open MeasureTheory Set Filter Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace SheTheorem.Moments

def net (T : ℝ≥0) (n : ℕ) : Finset ℝ≥0 :=
  (Finset.range n).image (fun i => (TopologicalSpace.denseSeq (Iic T) i).val)

theorem net_le (T : ℝ≥0) (n : ℕ) : ∀ r ∈ net T n, r ≤ T := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
  exact (TopologicalSpace.denseSeq (Iic T) i).property

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {K p : ℝ}

/-- A countable, measurable realization of the continuous path supremum. -/
def maximal (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :=
  ⨆ n, peak X (net T n) ω

theorem peak_mono (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    Monotone (fun n => peak X (net T n) ω) := by
  intro n k hn
  apply peak_le (peak_nn ..)
  intro r hr
  exact le_peak (Finset.image_mono _ (Finset.range_mono hn) hr) X ω

theorem peak_bdd {ω : Ω} (hK : 0 ≤ K) (hb : ∀ r ≤ T, |X r ω| ≤ K) :
    BddAbove (range (fun n => peak X (net T n) ω)) :=
  ⟨K,by rintro _ ⟨n,rfl⟩; exact peak_le hK fun r hr => hb r (net_le T n r hr)⟩

theorem maximal_le {ω : Ω} (hK : 0 ≤ K) (hb : ∀ r ≤ T, |X r ω| ≤ K) :
    maximal X T ω ≤ K :=
  ciSup_le fun n => peak_le hK fun r hr => hb r (net_le T n r hr)

theorem maximal_isLUB {ω : Ω} (hc : ContinuousOn (fun r => X r ω) (Iic T))
    (hK : 0 ≤ K) (hb : ∀ r ≤ T, |X r ω| ≤ K) :
    IsLUB ((fun r => |X r ω|) '' Iic T) (maximal X T ω) := by
  have hh : Continuous (fun r : Iic T => |X r.val ω|) :=
    (continuousOn_iff_continuous_domRestrict.mp hc).abs
  constructor
  · rintro _ ⟨r,hr,rfl⟩
    have hcl : IsClosed {q : Iic T | |X q.val ω| ≤ maximal X T ω} := isClosed_le hh continuous_const
    have hfull (q : Iic T) : |X q.val ω| ≤ maximal X T ω := by
      refine (TopologicalSpace.denseRange_denseSeq (Iic T)).induction_on q hcl (fun i => ?_)
      have hi : (TopologicalSpace.denseSeq (Iic T) i).val ∈ net T (i+1) :=
        Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self i))
      exact (le_peak hi X ω).trans (le_ciSup (peak_bdd hK hb) (i+1))
    exact hfull ⟨r,hr⟩
  · intro b h
    have hb' (r) (hr : r ≤ T) : |X r ω| ≤ b := h ⟨r,hr,rfl⟩
    exact maximal_le ((abs_nonneg _).trans (hb' T le_rfl)) hb'

variable {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} (hm : Martingale X F P)
    (hK : 0 ≤ K) (hb : ∀ᵐ ω ∂P, ∀ r ≤ T, |X r ω| ≤ K)

include hm in
omit [IsFiniteMeasure P] in
theorem maximal_meas (T : ℝ≥0) : Measurable (maximal X T) :=
  Measurable.iSup fun n => (peak_meas hm (net_le T n)).mono (F.le T) le_rfl

include hm hK hb

/-- Sharp strong Doob on the countable grid, for arbitrary real p > 1.
Only an a.s. bound is needed on the stopped process. -/
theorem strong_doob (hp : 1 < p) :
    (∫ ω, maximal X T ω ^ p ∂P) ≤ (p/(p-1)) ^ p * ∫ ω, |X T ω| ^ p ∂P := by
  have hp0 : 0 < p := by linarith
  have he : Tendsto (fun n => ∫ ω, peak X (net T n) ω ^ p ∂P)
      atTop (𝓝 (∫ ω, maximal X T ω ^ p ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => K^p)
      (fun n => (peak_pow_bound hm hK hb (net_le T n) hp0.le).1.aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro n
      filter_upwards [hb] with ω hw
      rw [Real.norm_of_nonneg (rpow_nonneg (peak_nn ..) _)]
      exact rpow_le_rpow (peak_nn ..) (peak_le hK fun r hr => hw r (net_le T n r hr)) hp0.le
    filter_upwards [hb] with ω hw
    exact (Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp
      (tendsto_atTop_ciSup (peak_mono X T ω) (peak_bdd hK hw))
  exact le_of_tendsto he (Eventually.of_forall fun n => strong_doob_grid hm hK hb hp _ (net_le T n))

/-- Strong Doob for the actual supremum on [0,T]. In particular the first
component supplies its integrability, even for merely a.e. continuous paths. -/
theorem strong_doob_continuous (hc : ∀ᵐ ω ∂P, ContinuousOn (fun r => X r ω) (Iic T))
    (hp : 1 < p) :
    Integrable (fun ω => (⨆ r : Iic T, |X r.val ω|) ^ p) P ∧
    (∫ ω, (⨆ r : Iic T, |X r.val ω|) ^ p ∂P) ≤
      (p/(p-1)) ^ p * ∫ ω, |X T ω| ^ p ∂P := by
  have he : (fun ω => (⨆ r : Iic T, |X r.val ω|) ^ p) =ᵐ[P] fun ω => maximal X T ω ^ p := by
    filter_upwards [hc,hb] with ω hw h
    rw [show (⨆ r : Iic T, |X r.val ω|) = maximal X T ω from ?_]
    have hl := maximal_isLUB hw hK h
    refine le_antisymm (ciSup_le fun r => hl.1 ⟨r.val,r.property,rfl⟩) (hl.2 ?_)
    rintro _ ⟨r,hr,rfl⟩
    exact le_ciSup (f := fun r : Iic T => |X r.val ω|)
      ⟨K,by rintro _ ⟨q,rfl⟩; exact h _ q.property⟩ ⟨r,hr⟩
  refine ⟨Integrable.congr ?_ he.symm,(integral_congr_ae he).trans_le (strong_doob hm hK hb hp)⟩
  refine Integrable.of_bound ((maximal_meas hm T).pow_const p).aestronglyMeasurable (K^p) ?_
  filter_upwards [hc,hb] with ω hw h
  have hh : 0 ≤ maximal X T ω := (abs_nonneg _).trans ((maximal_isLUB hw hK h).1 ⟨T,le_rfl,rfl⟩)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hh _)]
  exact Real.rpow_le_rpow hh (maximal_le hK h) (by linarith)

end SheTheorem.Moments
