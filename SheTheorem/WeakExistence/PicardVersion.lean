module

/- Past rational approximation adapted from SBM/PredictableVersion.lean at
https://github.com/zhenyao-sun/SBM-Nonuniqueness-Lean/tree/6ba7a902bfa220028bbb2840abdd04bd0e100e81

MIT License

Copyright (c) 2026 Zhenyao_Sun

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

public import SheTheorem.WeakExistence.PicardStep
public import SheTheorem.PredictableRead

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}

/-- A variable known at s can be used strictly after s. At s = 0 the
initial sigma algebra is also available on the initial slice. -/
theorem predictable_past {s : ℝ≥0} {f : Ω → ℝ} (hf : Measurable[F s] f) :
    Measurable[F.predictable] (fun p : ℝ≥0 × Ω => if s = 0 ∨ s < p.1 then f p.2 else 0) := by
  classical
  by_cases hs : s = 0
  · subst s
    simp only [true_or, ite_true]
    intro B hB
    convert (measurableSet_predictable_singleton_bot_prod (𝓕 := F) (hf hB)).union
      (measurableSet_predictable_Ioi_prod (𝓕 := F) (i := 0) (hf hB)) using 1
    ext ⟨t,ω⟩
    rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ t from bot_le) with e|e
    · subst t; simp
    · simp [e]
  · intro B hB
    have h1 := measurableSet_predictable_Ioi_prod (𝓕 := F) (i := s) (hf hB)
    have h2 := measurableSet_predictable_Ioi_prod (𝓕 := F) (i := s) MeasurableSet.univ
    by_cases hz : (0:ℝ) ∈ B
    · convert h1.union h2.compl using 1
      ext ⟨t,ω⟩
      by_cases ht : s < t <;> simp [hs,ht,hz]
    · convert h1 using 1
      ext ⟨t,ω⟩
      by_cases ht : s < t <;> simp [hs,ht,hz]

/-- A countable supply of past observations suffices. The output need not
range in a separable ambient L²(P). The null set can depend on the site. -/
theorem predictable_version_of_dictionary
    (Y : ℝ≥0 × ℝ → Lp ℝ 2 P) (s : ℕ → ℝ≥0) (Z : ℕ → Lp ℝ 2 P)
    (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable[F (s i)] (X i))
    (he : ∀ i, X i =ᵐ[P] (Z i : Ω → ℝ))
    (hd : ∀ i, Measurable (fun q => dist (Z i) (Y q)))
    (hc : ∀ q : ℝ≥0 × ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ i, (s i = 0 ∨ s i < q.1) ∧ dist (Z i) (Y q) < ε) :
    ∃ H : SolutionField Ω, PredictableField F H ∧
      ∀ q : ℝ≥0 × ℝ, (fun ω => H q.1 ω q.2) =ᵐ[P] (Y q : Ω → ℝ) := by
  classical
  let good (n i : ℕ) (q : ℝ≥0 × ℝ) :=
    (s i = 0 ∨ s i < q.1) ∧ dist (Z i) (Y q) < (1/2 : ℝ)^n
  have cover (n : ℕ) (q : ℝ≥0 × ℝ) : ∃ i, good n i q := hc q _ (by positivity)
  let idx (n : ℕ) (q : ℝ≥0 × ℝ) := Nat.find (cover n q)
  let H (t : ℝ≥0) (ω : Ω) (x : ℝ) := limsup (fun n => X (idx n (t,x)) ω) atTop
  refine ⟨H, ?_, fun q => ?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    let proj (z : (ℝ≥0 × Ω) × ℝ) := (z.1.1,z.2)
    have hp : Measurable proj := ((predictable_time (F := F)).comp measurable_fst).prodMk measurable_snd
    apply Measurable.limsup
    intro n
    have hidx : Measurable (idx n) := by
      apply measurable_find (cover n)
      intro i
      have hh : MeasurableSet {q : ℝ≥0 × ℝ | s i = 0 ∨ s i < q.1} := by
        by_cases hh : s i = 0
        · simp [hh]
        · simp only [hh,false_or]; exact measurableSet_lt measurable_const measurable_fst
      exact hh.inter (measurableSet_lt (hd i) (measurable_const (a := (1/2 : ℝ)^n)))
    let past (z : (ℝ≥0 × Ω) × ℕ) := if s z.2 = 0 ∨ s z.2 < z.1.1 then X z.2 z.1.2 else 0
    have hpast : Measurable past := measurable_from_prod_countable_left
      (fun i => predictable_past (hm i))
    convert hpast.comp (measurable_fst.prodMk (hidx.comp hp)) using 1
    funext z
    exact (ite_eq_left (Nat.find_spec (cover n (proj z))).1).symm
  · let d (n : ℕ) := Z (idx n q) - Y q
    have hs : Summable (fun n => ‖d n‖) := by
      apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ summable_geometric_two
      intro n
      rw [show d n = Z (idx n q) - Y q from rfl, ← dist_eq_norm]
      exact (Nat.find_spec (cover n q)).2.le
    have ha := Lp.hasSum_coeFn_tsum (f := d) (tsum_eNorm_ne_top_iff_summable_norm.mpr hs)
    filter_upwards [ha, ae_all_iff.mpr he, ae_all_iff.mpr
      (fun i => Lp.coeFn_sub (Z i) (Y q))] with ω hω hx hsub
    have ht : Tendsto (fun n => X (idx n q) ω) atTop (𝓝 (Y q ω)) := by
      simpa only [d,hsub,hx,Pi.sub_apply,sub_add_cancel,zero_add] using
        hω.summable.tendsto_atTop_zero.add_const (Y q ω)
    exact ht.limsup_eq
private theorem exists_past_rational {E : Type*} [PseudoMetricSpace E]
    (A : ℝ≥0 × ℝ → E) (hA : Continuous A) (p : ℝ≥0 × ℝ) (hp : 0 < p.1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ × ℚ, (Real.toNNReal (q.1 : ℝ)) < p.1 ∧
      dist (A (Real.toNNReal (q.1 : ℝ), (q.2 : ℝ))) (A p) < ε := by
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hA.continuousAt ε hε
  have hlower : max 0 ((p.1 : ℝ) - δ) < p.1 :=
    max_lt (show 0 < (p.1 : ℝ) from hp) (sub_lt_self _ hδ)
  obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn hlower
  obtain ⟨y, hy₁, hy₂⟩ := exists_rat_btwn (show p.2 - δ < p.2 + δ by linarith)
  have hr₀ : 0 ≤ (r : ℝ) := ((le_max_left _ _).trans hr₁.le)
  have hcoe : ((Real.toNNReal (r : ℝ) : ℝ≥0) : ℝ) = r := Real.coe_toNNReal _ hr₀
  refine ⟨(r, y), ?_, hnear ?_⟩
  · exact_mod_cast (show ((Real.toNNReal (r : ℝ) : ℝ≥0) : ℝ) < p.1 by rwa [hcoe])
  · simp only [Prod.dist_eq, NNReal.dist_eq, Real.dist_eq, max_lt_iff, hcoe]
    exact ⟨abs_lt.mpr ⟨by linarith [(le_max_right 0 ((p.1 : ℝ) - δ)).trans_lt hr₁],
        by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩


theorem predictable_version_of_continuous (Y : ℝ≥0 × ℝ → Lp ℝ 2 P)
    (hY : Continuous Y) (ha : ∀ q, AEStronglyMeasurable[F q.1] (Y q) P) :
    ∃ H : SolutionField Ω, PredictableField F H ∧
      ∀ q : ℝ≥0 × ℝ, (fun ω => H q.1 ω q.2) =ᵐ[P] (Y q : Ω → ℝ) := by
  obtain ⟨u,hu⟩ := exists_surjective_nat (ℚ × ℚ)
  let grid (v : ℚ × ℚ) : ℝ≥0 × ℝ := ((v.1 : ℝ).toNNReal, v.2)
  let g := grid ∘ u
  refine predictable_version_of_dictionary Y (fun i => (g i).1) (fun i => Y (g i))
    (fun i => (ha (g i)).mk _) (fun i => (ha (g i)).stronglyMeasurable_mk.measurable)
    (fun i => (ha (g i)).ae_eq_mk.symm) (fun i => (continuous_const.dist hY).measurable) ?_
  intro q ε hε
  rcases eq_or_lt_of_le (show 0 ≤ q.1 from bot_le) with hz|hp
  · obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp (hY.continuousAt (x := q)) ε hε
    obtain ⟨x,hx,hx'⟩ := exists_rat_btwn (show q.2 - δ < q.2 + δ by linarith)
    obtain ⟨i,hi⟩ := hu (0,x)
    refine ⟨i, Or.inl (by simp [g,hi,grid]), hnear ?_⟩
    simp only [g,Function.comp_apply,hi,grid,Prod.dist_eq,max_lt_iff,← hz]
    exact ⟨by simpa using hδ, by rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  · obtain ⟨a,ha',hd⟩ := exists_past_rational Y hY q hp hε
    obtain ⟨i,hi⟩ := hu a
    exact ⟨i, by rw [show g i = grid a by simp [g,hi]]; exact ⟨Or.inr ha',hd⟩⟩

variable {T : ℝ≥0} {θ μ : ℝ}

theorem finite_predictable_version (Y : Site T → Lp ℝ 2 P)
    (hY : Continuous Y) (ha : ∀ q, AEStronglyMeasurable[F q.1.val] (Y q) P) :
    ∃ H : SolutionField Ω, PredictableField F H ∧
      ∀ q : Site T, (fun ω => H q.1 ω q.2) =ᵐ[P] (Y q : Ω → ℝ) := by
  let c (q : ℝ≥0 × ℝ) : Site T := (⟨min q.1 T,min_le_right _ _⟩,q.2)
  have hc : Continuous c := ((continuous_fst.min continuous_const).subtype_mk _).prodMk continuous_snd
  obtain ⟨H,hH,h⟩ := predictable_version_of_continuous (Y ∘ c) (hY.comp hc)
    (fun q => (ha (c q)).mono (F.mono (min_le_left q.1 T)))
  refine ⟨H,hH,fun q => ?_⟩
  have he : c (q.1,q.2) = q := Prod.ext (Subtype.ext (min_eq_left q.1.property)) rfl
  simpa only [Function.comp_apply,he] using h (q.1,q.2)

/-- Produce the actual weighted pointwise class from a version and a uniform bound. -/
theorem realize (Y : Site T → Lp ℝ 2 P) {H : SolutionField Ω}
    (hH : PredictableField F H)
    (he : ∀ q : Site T, (fun ω => H q.1 ω q.2) =ᵐ[P] (Y q : Ω → ℝ))
    {D : ℝ} (hb : ∀ q, weight θ μ q * ‖Y q‖ ≤ D) :
    ∃ U : space P F 2 T θ μ, ∀ q, U.val q = weight θ μ q • Y q := by
  have hm (q : Site T) : MemLp (fun ω => H q.1 ω q.2) 2 P := (Lp.memLp (Y q)).ae_eq (he q).symm
  have hnorm (q : Site T) : (hm q).toLp _ = Y q := Lp.ext ((hm q).coeFn_toLp.trans (he q))
  obtain ⟨U,hU⟩ := exists_class hH hm (θ := θ) (μ := μ) (D := D)
    (fun q => by rw [hnorm]; exact hb q)
  refine ⟨U, fun q => Lp.ext ?_⟩
  filter_upwards [rep_ae U q, hU q, he q, Lp.coeFn_smul (weight θ μ q) (Y q)] with ω a b c d
  simp only [a,b,c,d,Pi.smul_apply,smul_eq_mul]

theorem realize_continuous (Y : Site T → Lp ℝ 2 P)
    (hY : Continuous Y) (ha : ∀ q, AEStronglyMeasurable[F q.1.val] (Y q) P)
    {D : ℝ} (hb : ∀ q, weight θ μ q * ‖Y q‖ ≤ D) :
    ∃ U : space P F 2 T θ μ, ∀ q, U.val q = weight θ μ q • Y q := by
  obtain ⟨_,hm,he⟩ := finite_predictable_version Y hY ha
  exact realize Y hm he hb

end SheTheorem.Picard
