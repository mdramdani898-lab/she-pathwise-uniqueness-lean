module
public import SheTheorem.WeakExistence.PathFamily

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Strip

abbrev Index := ℤ × ℕ
abbrev Limits := Index → ℝ

/-- Closed constraints in the topology of pointwise convergence. -/
def box (L : Limits) : Set (Plane → ℝ) :=
  {u | (∀ x, u (0,x) = 0) ∧ ∀ i : Index, Control u i.1 (CTem.seqExponent i.2).val (L i)}

variable {L : Limits}

theorem closed_box (L : Limits) : IsClosed (box L) := by
  rw [box,ofPred_and]
  apply IsClosed.inter
  · simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (continuous_apply _) continuous_const
  · simp only [Control,ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun n =>
      isClosed_iInter fun z => isClosed_iInter fun y => isClosed_iInter fun hz =>
      isClosed_iInter fun hy => isClosed_iInter fun hd =>
        isClosed_le ((continuous_apply _).dist (continuous_apply _)) continuous_const

theorem local_bound (hL : ∀ i, 0 < L i) (a : PositiveExponent) (t : ℝ) :
    ∀ᶠ s in 𝓝 t, ∀ u ∈ box L, ∀ x, temWeight a x * |u (s,x) - u (t,x)| ≤ 1 := by
  obtain ⟨m,hm⟩ := CTem.exists_seqExponent_le a
  let k := ⌊t⌋
  have hr : Tendsto (fun n : ℕ => 199 * L (k,m) * exp (CTem.seqExponent m).val * rate^n)
      atTop (𝓝 0) := by simpa using rate_zero.const_mul (199 * L (k,m) * exp (CTem.seqExponent m).val)
  obtain ⟨n,hn⟩ := (hr.eventually (gt_mem_nhds one_pos)).exists
  have ht : t ∈ Ioo ((k:ℝ)-1) (k+1) :=
    ⟨by dsimp [k]; linarith [Int.floor_le t], Int.lt_floor_add_one _⟩
  filter_upwards [isOpen_Ioo.mem_nhds ht,
    Metric.ball_mem_nhds t (show 0 < mesh n by unfold mesh; positivity)] with s hs hd u hu x
  exact (temporal_bound (CTem.seqExponent m).property.le hm (hL (k,m)) hs ht
    (Metric.mem_ball.mp hd).le (hu.2 (k,m)) x).trans hn.le

theorem box_bound (hL : ∀ i, 0 < L i) (a : PositiveExponent) (t : ℝ) :
    ∃ M : ℝ, ∀ u ∈ box L, ∀ x, temWeight a x * |u (t,x)| ≤ M := by
  let S := {s : ℝ | ∃ M : ℝ, ∀ u ∈ box L, ∀ x, temWeight a x * |u (s,x)| ≤ M}
  have tr {s r : ℝ} (hs : s ∈ S)
      (he : ∀ u ∈ box L, ∀ x, temWeight a x * |u (r,x) - u (s,x)| ≤ 1) : r ∈ S := by
    obtain ⟨M,hm⟩ := hs
    refine ⟨1+M,fun u hu x => ?_⟩
    have hh : |u (r,x)| ≤ |u (r,x) - u (s,x)| + |u (s,x)| := by
      simpa using abs_sub_le (u (r,x)) (u (s,x)) 0
    refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ temWeight a x from (exp_pos _).le)).trans ?_
    rw [mul_add]
    exact add_le_add (he u hu x) (hm u hu x)
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun r hr =>
    (local_bound hL a r).mono fun _ hh => tr hr hh
  have hp : IsOpen Sᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro r hr
    filter_upwards [local_bound hL a r] with s hs
    exact fun hm => hr (tr hm fun u hu x => by rw [abs_sub_comm]; exact hs u hu x)
  have hz : (0:ℝ) ∈ S := ⟨0,fun u hu x => by simp [hu.1 x]⟩
  have he := IsClopen.eq_univ (show IsClopen S from ⟨isOpen_compl_iff.mp hp,ho⟩) ⟨0,hz⟩
  exact show t ∈ S from he.symm ▸ mem_univ t

theorem compact_box (hL : ∀ i, 0 < L i) : IsCompact (box L) := by
  let a := CTem.seqExponent 0
  choose M hm using box_bound hL a
  let b (z : Plane) := M z.1 / temWeight a z.2
  apply (isCompact_univ_pi (fun z => isCompact_Icc (a := -b z) (b := b z))).of_isClosed_subset
    (closed_box L)
  intro u hu z _
  exact abs_le.mp ((le_div_iff₀' (show 0 < temWeight a z.2 from exp_pos _)).mpr (hm z.1 u hu z.2))

theorem box_eval (L : Limits) : Continuous (fun p : box L × Plane => p.1.val p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨u,z⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let k := ⌊z.1⌋
  let j := ⌊z.2⌋
  let c := 199 * (L (k,0) * exp ((CTem.seqExponent 0).val * |(j:ℝ)|))
  have hr : Tendsto (fun n : ℕ => c * rate^n) atTop (𝓝 0) := by simpa using rate_zero.const_mul c
  obtain ⟨n,hn⟩ := (hr.eventually (gt_mem_nhds (half_pos hε))).exists
  have hz := in_tile z
  have h₁ : Continuous (fun p : box L × Plane => p.1.val z) :=
    (continuous_apply z).comp (continuous_subtype_val.comp continuous_fst)
  have h₂ : Tendsto Prod.snd (𝓝 (u,z)) (𝓝 z) := continuous_snd.tendsto _
  filter_upwards [h₂.eventually ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz),
    h₂.eventually (Metric.ball_mem_nhds z (show 0 < mesh n by unfold mesh; positivity)),
    Metric.tendsto_nhds.mp (h₁.tendsto (u,z)) _ (half_pos hε)] with p hp hd he
  have ha := (p.1.property.2 (k,0) j n p.2 z hp hz (Metric.mem_ball.mp hd).le).trans_lt hn
  exact (dist_triangle _ (p.1.val z) _).trans_lt (by
    simpa only [add_halves] using add_lt_add ha he)

end SheTheorem.Strip
