module
public import SheTheorem.Linear.PointNoise
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear.Point
open WeightedConvolution HilbertIntegral

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a : ℝ}

def test (u : Lp ℝ 2 P) (L : Probe a) : State P a →L[ℝ] ℝ :=
  (innerSL ℝ u).comp (L.eval.compLpL 2 P)

theorem test_eq (u : Lp ℝ 2 P) (L : Probe a) (X : State P a) :
    test u L X = ∫ ω, u ω * L.test (X ω) ∂P := by
  rw [test,ContinuousLinearMap.comp_apply,innerSL_apply_apply,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [L.eval.coeFn_compLpL X] with ω hw
  rw [hw,Real.inner_apply,L.eval_eq (X ω) EventuallyEq.rfl,mul_comm]

theorem test_pure (u : Lp ℝ 2 P) (L : Probe a) (X : State P a) :
    test u L X = ⟪pureField u (L.dual_mem.toLp _),X⟫_ℝ := by
  rw [test,ContinuousLinearMap.comp_apply,innerSL_apply_apply,inner_pure_left]
  rfl

variable [IsProbabilityMeasure P] (W : WhiteNoise P F) (ε : ℝ≥0)
  (u : Lp ℝ 2 P) (v : FieldL2 P)

def Dual : Prop :=
  ∀ {H : SolutionField Ω} (h : PredictableField F H)
    (hf : MemLp (zeroExtendField H) 2 (noiseMeasure P)),
    ⟪u,Smooth.value W ε h hf⟫_ℝ = ⟪v,hf.toLp _⟫_ℝ

/-- A single dual density tests all Walsh terms, before smoothing.
It follows from the contractive graph of the integral. -/
theorem dual_exists : ∃ v, Dual W ε u v := by
  let A := Smooth.compatible W ε
  let B := A.map (LinearMap.fst ℝ (FieldL2 P) (Lp ℝ 2 P))
  have hs (p : B) : ∃ z, (p.val,z) ∈ A := by
    obtain ⟨⟨x,z⟩,hx,he⟩ := p.property
    change x = p.val at he
    subst x
    exact ⟨z,hx⟩
  choose Z hZ using hs
  have hu (p : B) (z : Lp ℝ 2 P) (hz : (p.val,z) ∈ A) : Z p = z := by
    have h := Smooth.graph_dist W ε (p := (p.val,Z p)) (q := (p.val,z)) (hZ p) hz
    exact dist_le_zero.mp (by simpa using h)
  let R : B →ₗ[ℝ] Lp ℝ 2 P :=
    { toFun := Z
      map_add' := fun x y => hu _ _ (A.add_mem (hZ x) (hZ y))
      map_smul' := fun c x => hu _ _ (A.smul_mem c (hZ x)) }
  let T := R.mkContinuous 1 (by
    intro p
    have h := Smooth.graph_dist W ε (p := (p.val,Z p)) (q := 0) (hZ p) A.zero_mem
    simpa [R] using h)
  obtain ⟨g,hg,_⟩ := exists_extension_norm_eq B ((innerSL ℝ u).comp T)
  refine ⟨(InnerProductSpace.toDual ℝ _).symm g,?_⟩
  intro H h hf
  have hy := Smooth.value_compatible W ε h hf
  let p : B := ⟨hf.toLp _,⟨_,hy,rfl⟩⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact (congrArg (fun y => ⟪u,y⟫_ℝ) (hu p _ hy).symm).trans (hg p).symm

variable {W ε u v}
theorem Dual.project (hv : Dual W ε u v) (D : Data P F s t a) (Y : Trial P F s t a)
    (L : Probe a) (hr : r ∈ Ioc s t) :
    test u L (Smooth.noise W ε D.β Y D.positive (Ioc_subset_Icc_self hr)) =
      ∫ z, v z * L.test (heatRows (D.β.mul Y) s r z) ∂noiseMeasure P := by
  let hq := Ioc_subset_Icc_self hr
  let K := heatInput W (D.β.predictable Y) D.positive.le (D.β.finite Y D.positive hq)
  have hk : Rows (heatRows (D.β.mul Y) s r) K.val :=
    heatInput_rows W (D.β.predictable Y) D.positive.le (D.β.finite Y D.positive hq)
  obtain ⟨f,hf,he⟩ := Smooth.columns W ε D.β Y D.positive hq hr.1
  let b := L.dual_mem.toLp _
  have hproj : (∫ z, v z * L.test (heatRows (D.β.mul Y) s r z) ∂noiseMeasure P) =
      ⟪pureField v b,K.val⟫_ℝ := by
    rw [inner_pure_left,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hk.agrees,(innerSL ℝ b).coeFn_compLp K.val] with z hz hw
    rw [hw,Real.inner_apply]
    exact congrArg (v z * ·) (L.eval_eq _ hz).symm
  rw [hproj,test_pure,hf.pairing,hk.pairing]
  apply integral_congr_ae
  filter_upwards [he,Smooth.domain D.β Y D.positive hq] with x hx hd
  let h := D.β.predictable Y
  let hh := (heatDomain_iff_memLp h).mp hd
  rw [Smooth.site,dite_eq_left hd] at hx
  have hc : (hh.toLp _ : _ → ℝ) =ᵐ[noiseMeasure P] fun z => heatRows (D.β.mul Y) s r z x := hh.coeFn_toLp
  rw [pair_column u _ hx.symm,pair_column v _ hc]
  exact congrArg (b x * ·) (hv _ _)

end SheTheorem.Linear.Point
