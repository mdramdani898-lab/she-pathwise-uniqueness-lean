module
public import SheTheorem.Linear.SmoothPolarization
public import SheTheorem.Linear.SmoothGlobal

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SheTheorem.Linear.Smooth
open WeightedConvolution

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H G : SolutionField Ω} (W : WhiteNoise P F)
    (ε T : ℝ≥0) (D E : SpatialCell)


variable {W ε D E} {X Y : ℝ≥0 → Ω → ℝ}

/-- Equation (30) in compensated-product form. The compensator is the
continuous deterministic function t ↦ t ⟪Pε 1_D, Pε 1_E⟫ on the full half-line. -/
theorem equation30 [F.IsComplete P] (hx : Version W ε D X) (hy : Version W ε E Y) :
    Martingale (fun t ω => X t ω * Y t ω - (t:ℝ) * covariance ε D E) F P := by
  apply by_intervals
  intro T
  let h := coeff_pred (Ω := Ω) (F := F) ε T D
  let g := coeff_pred (Ω := Ω) (F := F) ε T E
  let hf := coeff_mem (P := P) ε T D
  let gf := coeff_mem (P := P) ε T E
  obtain ⟨U,mu,eu,_,bu⟩ := exists_continuous_compensated W h hf
  obtain ⟨V,mv,ev,_,bv⟩ := exists_continuous_compensated W g gf
  have b := compensatedSquare_martingale W (both_pred h g) (both_mem hf gf)
    (mu.add mv) (fun t => by
      rw [both_integral W h g hf gf]
      exact ((eu t).add (ev t)).trans (Lp.coeFn_add _ _).symm)
  refine ⟨_,((b.sub bu).sub bv).smul (1/2:ℝ),?_⟩
  intro t ht
  have ex := hx.version t
  have ey := hy.version t
  rw [← M_window W ε D ht] at ex
  rw [← M_window W ε E ht] at ey
  filter_upwards [ex.trans (eu t).symm,ey.trans (ev t).symm] with ω xw yw
  have d (A : SpatialCell) (q : ℝ≥0) (hq : q ∈ Ioc 0 t) :
      coeff Ω ε T A q ω = profile ε A :=
    coeff_eq ε T A ⟨hq.1,hq.2.trans ht⟩ ω
  have ed := deterministic_energy (profile_mem ε D) (d D)
  have ee := deterministic_energy (profile_mem ε E) (d E)
  have ef := deterministic_energy (H := coeff Ω ε T D + coeff Ω ε T E) (t := t) (ω := ω)
    ((profile_mem ε D).add (profile_mem ε E)) (fun q hq => by
      simp only [Pi.add_apply,d D q hq,d E q hq])
  simp only [Pi.add_apply] at ef
  rw [polarization _ _ (profile_mem ε D) (profile_mem ε E)] at ef
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,compensatedSquare,Pi.add_apply,
    xw,yw,ef,ed,ee,covariance]
  ring

theorem exists_equation30 [F.IsComplete P] (W : WhiteNoise P F) (ε : ℝ≥0) (D E : SpatialCell) :
    ∃ X Y, Version W ε D X ∧ Version W ε E Y ∧
      Martingale (fun t ω => X t ω * Y t ω - (t:ℝ) * covariance ε D E) F P := by
  obtain ⟨X,hx⟩ := global_M W ε D
  obtain ⟨Y,hy⟩ := global_M W ε E
  exact ⟨X,Y,hx,hy,equation30 hx hy⟩

end SheTheorem.Linear.Smooth
