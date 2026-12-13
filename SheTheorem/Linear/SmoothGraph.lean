module
public import SheTheorem.Linear.SmoothMeasure

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear.Smooth
open WeightedConvolution

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {u v : FieldL2 P} {X Y : Bundle P}

def Link (u : FieldL2 P) (X : Bundle P) : Prop :=
  ∃ H : SolutionField Ω, Reads H X ∧ (u : ℝ × Ω × ℝ → ℝ) =ᵐ[noiseMeasure P] zeroExtendField H

theorem Link.sub (hx : Link u X) (hy : Link v Y) : Link (u-v) (X-Y) := by
  obtain ⟨H,hx,hu⟩ := hx
  obtain ⟨G,hy,hv⟩ := hy
  refine ⟨H-G,hx.sub hy,?_⟩
  filter_upwards [hu,hv,Lp.coeFn_sub u v] with p h k e
  simp only [e,Pi.sub_apply,h,k,zeroExtendField]
  split <;> simp

theorem Link.smul (hx : Link u X) (c : ℝ) : Link (c • u) (c • X) := by
  obtain ⟨H,hx,hu⟩ := hx
  refine ⟨c • H,?_,?_⟩
  · filter_upwards [hx,Lp.coeFn_smul c X] with p hp he
    rw [he,Pi.smul_apply]
    filter_upwards [hp,Lp.coeFn_smul c (X p)] with x hh h
    simp only [h,Pi.smul_apply,hh,row,zeroExtendField]
    split <;> simp
  filter_upwards [hu,Lp.coeFn_smul c u] with p hp he
  simp only [he,Pi.smul_apply,hp,zeroExtendField]
  split <;> simp

theorem Link.add (hx : Link u X) (hy : Link v Y) : Link (u+v) (X+Y) := by
  simpa only [neg_one_smul,sub_neg_eq_add] using hx.sub (hy.smul (-1))

theorem link_zero : Link (P := P) 0 0 := by
  refine ⟨0,?_,?_⟩
  · filter_upwards [Lp.coeFn_zero (E := Space 0) (p := 2) (μ := base P)] with p hp
    rw [hp,Pi.zero_apply]
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := spatialMeasure 0)] with x hx
    rw [hx]; simp [row,zeroExtendField]
  filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := noiseMeasure P)] with p hp
  rw [hp]; simp [zeroExtendField]

variable [IsProbabilityMeasure P] (W : WhiteNoise P F) (ε : ℝ≥0)

theorem Link.norm_eq (hx : Link u X) : ‖u‖ = ‖X‖ := by
  obtain ⟨H,hx,hu⟩ := hx
  have hf := (Lp.memLp u).ae_eq hu
  rw [← hx.norm hf,show u = hf.toLp _ from Lp.ext (hu.trans hf.coeFn_toLp.symm)]

/-- The algebraic graph of the elementary Walsh sums. Each generator pairs
a predictable rectangle with its past-event-restricted M increment. -/
def generators : Set (FieldL2 P × Lp ℝ 2 P) :=
  {p | ∃ (s t : ℝ≥0) (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[F s] A)
    (D : SpatialCell), p = ((block_mem (P := P) hst hA D).toLp _,
      restrictL2 (F.le s _ hA) (M W ε D t - M W ε D s))}

def sums := Submodule.span ℝ (generators W ε)

def compatible : Submodule ℝ (FieldL2 P × Lp ℝ 2 P) where
  carrier := {p | ∃ (X : Bundle P) (k : Scalar P F), Link p.1 X ∧
    Link k.val (act P ε X) ∧ p.2 = closureIntegral W k}
  zero_mem' := ⟨0,0,link_zero,by rw [map_zero]; exact link_zero,by simp⟩
  add_mem' := by
    rintro p q ⟨X,k,hx,hk,he⟩ ⟨Y,l,hy,hl,hf⟩
    exact ⟨X+Y,k+l,hx.add hy,by rw [map_add]; exact hk.add hl,by simp [he,hf]⟩
  smul_mem' := by
    rintro c p ⟨X,k,hx,hk,he⟩
    exact ⟨c • X,c • k,hx.smul c,by rw [map_smul]; exact hk.smul c,by simp [he]⟩

theorem value_compatible {H : SolutionField Ω} (h : PredictableField F H)
    (hf : MemLp (zeroExtendField H) 2 (noiseMeasure P)) :
    (hf.toLp _,value W ε h hf) ∈ compatible W ε := by
  obtain ⟨X,hx⟩ := read_exists h hf
  let g := mem ε h hf
  exact ⟨X,⟨_,(pred ε h).mem_closure g⟩,⟨H,hx,hf.coeFn_toLp⟩,
    ⟨_,hx.act ε,g.coeFn_toLp⟩,rfl⟩

theorem sums_le : sums W ε ≤ compatible W ε := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s,t,hst,A,hA,D,rfl⟩
  rw [← block_value W ε D hst hA]
  exact value_compatible W ε _ _

theorem graph_dist {p q : FieldL2 P × Lp ℝ 2 P}
    (hp : p ∈ compatible W ε) (hq : q ∈ compatible W ε) :
    dist p.2 q.2 ≤ dist p.1 q.1 := by
  obtain ⟨X,k,hx,hk,he⟩ := (compatible W ε).sub_mem hp hq
  rw [dist_eq_norm,dist_eq_norm]
  change ‖(p-q).2‖ ≤ ‖(p-q).1‖
  rw [he,LinearIsometry.norm_map,hx.norm_eq]
  change ‖k.val‖ ≤ _
  rw [hk.norm_eq]
  exact act_contract ε _

end SheTheorem.Linear.Smooth
