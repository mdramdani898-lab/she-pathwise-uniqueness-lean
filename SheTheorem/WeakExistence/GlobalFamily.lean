module
public import SheTheorem.WeakExistence.ContinuousFamily

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {T R : ℝ≥0} {W : WhiteNoise P F} {f : CTem}
    {V V' : ℕ → SolutionField Ω} {b σ : Coefficient} {γ : ℝ} {φ : StateMollifier}

theorem FamilyAt.change (h : FamilyAt b σ φ W f T V)
    (hb : Measurable b) (hs : Measurable σ) (hr : R ≤ T)
    (hc : ∀ n, 0 < n → ∀ ω, Continuous (fun p : ℝ≥0 × ℝ => V' n p.1 ω p.2))
    (hp : ∀ n, 0 < n → PredictableField F (V' n))
    (hi : ∀ n, 0 < n → ∀ ω x, V' n 0 ω x = f x)
    (he : ∀ n, 0 < n → ∀ p : Site R,
      (fun ω => V n p.1 ω p.2) =ᵐ[P] fun ω => V' n p.1 ω p.2) :
    FamilyAt b σ φ W f R V' := by
  refine ⟨hc,hp,hi,fun n hn => ((h.equation n hn).restrict hr).transfer hb
    (measurable_regularizeState φ hs n) (h.predictable n hn) (hp n hn) (he n hn),fun β => ?_⟩
  obtain ⟨M,A,ha⟩ := h.bounds β
  exact ⟨M,A,fun n hn => (ha n hn).transfer hr (he n hn)⟩

omit [IsProbabilityMeasure P] in
theorem predictable_of_modification [F.IsComplete P] {H : SolutionField Ω}
    (hc : ∀ ω, Continuous (fun p : ℝ≥0 × ℝ => H p.1 ω p.2))
    (hm : ∀ t x, ∃ Y : SolutionField Ω, PredictableField F Y ∧
      (fun ω => H t ω x) =ᵐ[P] fun ω => Y t ω x) : PredictableField F H := by
  apply Strip.predictable_of_continuous hc
  intro t x
  obtain ⟨Y,hy,he⟩ := hm t x
  have hy' : Measurable[F t] (fun ω => Y t ω x) := by
    have h := hy.measurable_section t
    let : MeasurableSpace Ω := F t
    exact h.comp (measurable_id.prodMk (measurable_const (a := x)))
  intro S hS
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hy' hS)
  filter_upwards [he] with ω hw
  exact show H t ω x ∈ S ↔ Y t ω x ∈ S from by rw [hw]

/-- The same fields solve all finite horizons. No interchange of arbitrary
time quantifiers with probability-one events is used for the mild equation. -/
theorem global_continuous_family [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)
    (h : ConditionHAt b σ γ) (hb : Measurable b) (hs : Measurable σ)
    (φ : StateMollifier) (f : CTem) :
    ∃ V, ∀ T, FamilyAt b σ φ W f T V := by
  classical
  choose U hu using fun i : ℕ => continuous_family W h hb hs φ f i
  let agree (n : ℕ) (ω : Ω) := ∀ i j : ℕ, i ≤ j → ∀ q : Site i,
    U i n q.1 ω q.2 = U j n q.1 ω q.2
  have ha (n : ℕ) (hn : 0 < n) : ∀ᵐ ω ∂P, agree n ω := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases hij : i ≤ j
    · exact ((hu i).compatible h hb hs (hu j) (by exact_mod_cast hij) hn).mono fun _ e _ => e
    · exact ae_of_all _ fun _ he => False.elim (hij he)
  let V (n : ℕ) (t : ℝ≥0) (ω : Ω) (x : ℝ) :=
    if agree n ω then U ⌈t⌉₊ n t ω x else f x
  have eq (n : ℕ) (ω : Ω) (hw : agree n ω) (i : ℕ) (t : ℝ≥0) (ht : t ≤ i) (x : ℝ) :
      V n t ω x = U i n t ω x := by
    simp only [V,ite_eq_left hw]
    exact hw _ i (Nat.ceil_le.mpr ht) (⟨t,Nat.le_ceil t⟩,x)
  have hc (n : ℕ) (hn : 0 < n) (ω : Ω) :
      Continuous (fun p : ℝ≥0 × ℝ => V n p.1 ω p.2) := by
    by_cases hw : agree n ω
    · apply continuous_iff_continuousAt.mpr
      intro p
      obtain ⟨i,hi⟩ := exists_nat_gt p.1
      apply ((hu i).continuous n hn ω).continuousAt.congr
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hi)] with q hq
      exact (eq n ω hw i q.1 hq.le q.2).symm
    · simp only [V,ite_eq_right hw]
      exact f.toContinuousMap.continuous.comp continuous_snd
  have hp (n : ℕ) (hn : 0 < n) : PredictableField F (V n) := by
    apply predictable_of_modification (P:=P) (hc n hn)
    exact fun t x => ⟨_,(hu ⌈t⌉₊).predictable n hn,
      (ha n hn).mono fun ω hw => eq n ω hw _ t (Nat.le_ceil t) x⟩
  have hi (n : ℕ) (hn : 0 < n) (ω : Ω) (x : ℝ) : V n 0 ω x = f x := by
    by_cases hw : agree n ω
    · exact (eq n ω hw 0 0 bot_le x).trans ((hu 0).start n hn ω x)
    · simp [V,hw]
  refine ⟨V,fun T => (hu ⌈T⌉₊).change hb hs (Nat.le_ceil T) hc hp hi ?_⟩
  intro n hn q
  filter_upwards [ha n hn] with ω hw
  exact (eq n ω hw _ _ (q.1.property.trans (Nat.le_ceil T)) _).symm

end SheTheorem.Picard
