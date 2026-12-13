module
public import SheTheorem.WeakExistence.CompactStrips

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Strip
open Picard

variable {L : Limits} (hL : ∀ i, 0 < L i)

def slice (hL : ∀ i, 0 < L i) (p : box L × ℝ≥0) : CTem where
  toContinuousMap := ⟨fun x => p.1.val (p.2,x),
    (box_eval L).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id'))⟩
  bounded a := by
    obtain ⟨M,hM⟩ := box_bound hL a p.2
    exact ⟨M,hM _ p.1.property⟩

/-- The pointwise compact box maps continuously into every weighted
uniform coordinate. The uniform tail uses the bound at half the exponent. -/
theorem continuous_slice : Continuous (slice hL) := by
  rw [CTem.continuous_iff_weighted]
  intro μ
  let ν : PositiveExponent := ⟨μ.val / 2,half_pos μ.property⟩
  let Y (p : box L × ℝ≥0) := (slice hL p).weighted μ
  have hc : Continuous (fun z : (box L × ℝ≥0) × ℝ => Y z.1 z.2) :=
    ((continuous_exp.comp (continuous_const.mul continuous_snd.abs))).mul
      ((box_eval L).comp (continuous_fst.fst.prodMk
        ((NNReal.continuous_coe.comp continuous_fst.snd).prodMk continuous_snd)))
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M,hM⟩ := box_bound hL ν p.2
  have htail : Tendsto (fun x => temWeight ν x * (1+M)) (cocompact ℝ) (𝓝 0) := by
    simpa using (CTem.temWeight_decay ν).mul_const (1+M)
  obtain ⟨K,hK,hK'⟩ := mem_cocompact.mp (htail.eventually
    (gt_mem_nhds (show 0 < ε/4 by positivity)))
  let N := {z : (box L × ℝ≥0) × ℝ | dist (Y z.1 z.2) (Y p z.2) < ε/2}
  have hN : IsOpen N := isOpen_lt (hc.dist ((Y p).continuous.comp continuous_snd)) continuous_const
  have hi : {p} ×ˢ K ⊆ N := by
    rintro ⟨q,x⟩ ⟨hq,_⟩
    change q = p at hq
    subst q
    exact show dist (Y p x) (Y p x) < ε/2 by rw [dist_self]; positivity
  obtain ⟨U,V,hU,_,hpu,hkv,hUV⟩ := generalized_tube_lemma isCompact_singleton hK hN hi
  have ht := ((NNReal.continuous_coe.comp continuous_snd).tendsto p).eventually
    (local_bound hL ν p.2)
  filter_upwards [hU.mem_nhds (hpu (mem_singleton p)),ht] with q hq hC
  refine lt_of_le_of_lt (b := ε/2) ?_ (half_lt_self hε)
  apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
  intro x
  by_cases hx : x ∈ K
  · exact le_of_lt (show dist (Y q x) (Y p x) < ε/2 from @hUV (q,x) ⟨hq,hkv hx⟩)
  have hx' : temWeight ν x * (1+M) < ε/4 := @hK' x hx
  have hsmall (z : box L × ℝ≥0) (hz : temWeight ν x * |z.1.val (z.2,x)| ≤ 1+M) :
      ‖Y z x‖ < ε/4 := by
    have hw : temWeight μ x = temWeight ν x * temWeight ν x := by
      unfold temWeight
      rw [← exp_add]; congr 1; dsimp [ν]; ring
    rw [Real.norm_eq_abs,show Y z x = temWeight μ x * z.1.val (z.2,x) from rfl,abs_mul,
      abs_of_pos (show 0 < temWeight μ x from exp_pos _),hw,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hz (exp_pos _).le).trans_lt hx'
  have hq' : temWeight ν x * |q.1.val (q.2,x)| ≤ 1+M := by
    let u := q.1.val
    have hh : |u (q.2,x)| ≤ |u (q.2,x) - u (p.2,x)| + |u (p.2,x)| := by
      simpa using abs_sub_le (u (q.2,x)) (u (p.2,x)) 0
    refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ temWeight ν x from (exp_pos _).le)).trans ?_
    rw [mul_add]
    exact add_le_add (hC _ q.1.property x) (hM _ q.1.property x)
  have hp' := (hM _ p.1.property x).trans (le_add_of_nonneg_left zero_le_one)
  exact (dist_le_norm_add_norm (Y q x) (Y p x)).trans (by linarith [hsmall q hq',hsmall p hp'])

def restore (hL : ∀ i, 0 < L i) (f : CTem) (p : box L × ℝ≥0) : CTem where
  toContinuousMap := (slice hL p).toContinuousMap + (CTem.heat p.2 f).toContinuousMap
  bounded a := by
    obtain ⟨M,hm⟩ := (slice hL p).bounded a
    obtain ⟨N,hn⟩ := (CTem.heat p.2 f).bounded a
    refine ⟨M+N,fun x => ?_⟩
    refine (mul_le_mul_of_nonneg_left (abs_add_le (slice hL p x) (CTem.heat p.2 f x))
      (show 0 ≤ temWeight a x from (exp_pos _).le)).trans ?_
    rw [mul_add]
    exact add_le_add (hm x) (hn x)

theorem continuous_restore (f : CTem) : Continuous (restore hL f) := by
  apply CTem.continuous_iff_weighted.mpr
  intro a
  convert (CTem.continuous_iff_weighted.mp (continuous_slice hL) a).add
    ((CTem.continuous_iff_weighted.mp (CTem.continuous_heat_path f) a).comp
      (continuous_snd (X:=box L))) using 1
  funext p
  ext x
  exact mul_add _ _ _

def restorePath (hL : ∀ i, 0 < L i) (f : CTem) : box L → FieldPath :=
  fun u => ⟨fun t => restore hL f (u,t),(continuous_restore hL f).comp
    (continuous_const.prodMk continuous_id')⟩

theorem compact_paths (f : CTem) : IsCompact (range (restorePath hL f)) := by
  let : CompactSpace (box L) := isCompact_iff_compactSpace.mp (compact_box hL)
  exact isCompact_range (ContinuousMap.continuous_of_continuous_uncurry _ (continuous_restore hL f))

end SheTheorem.Strip
