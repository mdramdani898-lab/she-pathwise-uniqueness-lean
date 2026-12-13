module
public import SheTheorem.WeakExistence.RegularizedCoupling

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw

variable {Ω Z : Type*} [m : MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {W : WhiteNoise P F} {C : Ω → Z}

def Reads (W : WhiteNoise P F) (C : Ω → Z) (s : Set (ℝ × ℝ)) :=
  ∃ A : NoiseSet, A.carrier = s ∧ ∃ g : Z → ℝ, Measurable g ∧
    ∀ᵐ ω ∂P, g (C ω) = W.value A ω

def rv (W : WhiteNoise P F) (A : NoiseSet) := (W.secondMoment A).1.toLp (W.value A)

theorem rv_norm (W : WhiteNoise P F) (A : NoiseSet) :
    ‖rv W A‖ ^ 2 = volume.real A.carrier := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,← (W.secondMoment A).2]
  apply integral_congr_ae
  filter_upwards [(W.secondMoment A).1.coeFn_toLp] with ω hw
  simp only [rv,hw,Real.inner_apply,sq]

def minus (A B : NoiseSet) : NoiseSet :=
  ⟨A.carrier \ B.carrier,A.measurable.diff B.measurable,fun _ h => A.nonnegTime _ h.1,
    ne_top_of_le_ne_top A.finiteVolume (measure_mono sdiff_subset)⟩

theorem rv_dist (W : WhiteNoise P F) {A B : NoiseSet} (h : B.carrier ⊆ A.carrier) :
    dist (rv W B) (rv W A) = √(volume.real (A.carrier \ B.carrier)) := by
  have he : rv W A = rv W (minus A B) + rv W B :=
    W.value_union_L2 _ _ _ disjoint_sdiff_self_left (sdiff_union_of_subset h).symm
  rw [dist_comm,dist_eq_norm,he,add_sub_cancel_right]
  change _ = √(volume.real (minus A B).carrier)
  rw [← rv_norm W,Real.sqrt_sq (norm_nonneg _)]

theorem Reads.get {A : NoiseSet} (h : Reads W C A.carrier) :
    ∃ g : Z → ℝ, Measurable g ∧ ∀ᵐ ω ∂P, g (C ω) = W.value A ω := by
  obtain ⟨B,he,hb⟩ := h
  have eq : B = A := by cases A; cases B; congr
  exact eq ▸ hb

variable {s t : Set (ℝ × ℝ)}

theorem Reads.empty : Reads W C ∅ := by
  let A : NoiseSet := ⟨∅,.empty,by simp,by simp⟩
  refine ⟨A,rfl,fun _ => 0,measurable_const,?_⟩
  filter_upwards [W.value_union_ae A A A (by simp [A]) (by simp [A])] with ω hw
  linarith

theorem Reads.union (hs : Reads W C s) (ht : Reads W C t) (hd : Disjoint s t) :
    Reads W C (s ∪ t) := by
  obtain ⟨A,rfl,g,hg,ha⟩ := hs
  obtain ⟨B,rfl,f,hf,hb⟩ := ht
  let D : NoiseSet := ⟨_,A.measurable.union B.measurable,fun p hp =>
    hp.elim (A.nonnegTime p) (B.nonnegTime p),
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨A.finiteVolume,B.finiteVolume⟩)
      (measure_union_le _ _)⟩
  refine ⟨D,rfl,fun z => g z + f z,hg.add hf,?_⟩
  filter_upwards [ha,hb,W.value_union_ae A B D hd rfl] with ω h₁ h₂ h₃
  rw [h₁,h₂,h₃]

theorem Reads.diff (hs : Reads W C s) (ht : Reads W C t) (h : t ⊆ s) :
    Reads W C (s \ t) := by
  obtain ⟨A,rfl,g,hg,ha⟩ := hs
  obtain ⟨B,rfl,f,hf,hb⟩ := ht
  refine ⟨minus A B,rfl,fun z => g z - f z,hg.sub hf,?_⟩
  filter_upwards [ha,hb,W.value_union_ae (minus A B) B A disjoint_sdiff_self_left
    (sdiff_union_of_subset h).symm] with ω h₁ h₂ h₃
  rw [h₁,h₂,h₃,add_sub_cancel_right]

/-- L² convergence gives a single measurable decoder by a deterministic subsequence.
The union may miss a null part of the target (notably the time-zero slice). -/
theorem Reads.exhaust (A : NoiseSet) (u : ℕ → Set (ℝ × ℝ))
    (hm : Monotone u) (hu : ∀ n, Reads W C (u n)) (hs : ∀ n, u n ⊆ A.carrier)
    (hn : volume (A.carrier \ ⋃ n, u n) = 0) : Reads W C A.carrier := by
  choose B he g hg ha using hu
  have hd : Tendsto (fun n => volume (A.carrier \ u n)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (μ:=volume) (s:=fun n => A.carrier \ u n)
      (fun n => (A.measurable.diff (he n ▸ (B n).measurable)).nullMeasurableSet)
      (fun i j hij => sdiff_subset_sdiff_right (hm hij))
      ⟨0,ne_top_of_le_ne_top A.finiteVolume (measure_mono sdiff_subset)⟩
    rw [sdiff_iUnion] at hn
    simpa only [hn,Function.comp_def] using ht
  have hl : Tendsto (fun n => rv W (B n)) atTop (𝓝 (rv W A)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hb (n) : (B n).carrier ⊆ A.carrier := by rw [he]; exact hs n
    simp_rw [fun n => rv_dist W (hb n),he]
    simpa [Measure.real] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp hd).sqrt
  obtain ⟨k,_,hk⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  refine ⟨A,rfl,fun z => limsup (fun n => g (k n) z) atTop,
    Measurable.limsup (fun n => hg _),?_⟩
  filter_upwards [hk,ae_all_iff.mpr ha,ae_all_iff.mpr fun n =>
    (W.secondMoment (B n)).1.coeFn_toLp,(W.secondMoment A).1.coeFn_toLp] with ω ht hw hb hA
  simp only [rv,hb,hA] at ht
  simp only [hw]
  exact ht.limsup_eq

theorem Reads.disjointUnion {u : ℕ → Set (ℝ × ℝ)}
    (hd : Pairwise (fun i j => Disjoint (u i) (u j))) (hu : ∀ i, Reads W C (u i))
    (hf : volume (⋃ i, u i) ≠ ∞) : Reads W C (⋃ i, u i) := by
  let v (n : ℕ) := ⋃ i < n, u i
  have hv (n) : Reads W C (v n) := by
    induction n with
    | zero => simpa [v] using (Reads.empty (W:=W) (C:=C))
    | succ n ih =>
      rw [show v (n+1) = v n ∪ u n by ext x; simp [v]; grind]
      exact ih.union (hu n) (disjoint_iUnion_left.mpr fun i =>
        disjoint_iUnion_left.mpr fun hi => hd hi.ne)
  have hm : Monotone v := by
    intro i j hij x hx
    obtain ⟨k,hk,h⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨k,hk.trans_le hij,h⟩
  choose B he _ using hu
  let A : NoiseSet := ⟨_,.iUnion (fun i => he i ▸ (B i).measurable),by
    intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    exact (B i).nonnegTime p (by rwa [he]),hf⟩
  have eq : A.carrier = ⋃ i, v i := by
    ext x
    simp only [A,v,mem_iUnion,exists_prop]
    exact ⟨fun ⟨i,hi⟩ => ⟨i+1,i,by omega,hi⟩,fun ⟨_,i,_,hi⟩ => ⟨i,hi⟩⟩
  exact Reads.exhaust A v hm hv (fun n => eq.symm ▸ subset_iUnion v n) (by rw [← eq]; simp)

end SheTheorem.JointLaw
