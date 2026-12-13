module
public import SheTheorem.Moments.WindowTen
public import SheTheorem.WalshStoppedEnergy

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H : SolutionField Ω} {T : ℝ≥0} {M : Ω → ℝ}
    (W : WhiteNoise P F) (h : PredictableField F H)
    (hf : MemLp (zeroExtendField (timeWindow 0 T H)) 2 (volume.prod (P.prod volume)))

def single {s t : ℝ≥0} (hst : s ≤ t) (D : SpatialCell) {η : Ω → ℝ}
    (ha : Measurable[F s] η) (hm : MemLp η 2 P) : GridRep P F :=
  let g : ElementaryGrid 1 := ⟨fun _ => s,fun _ => t,fun _ => hst,by
    intro i j hij
    exact False.elim ((lt_irrefl i) (Subsingleton.elim j i ▸ hij))⟩
  ⟨1,g,fun _ => ⟨1,fun _ => D,fun _ => η,fun _ => ha,fun _ => hm⟩⟩

def density (s t : ℝ≥0) (D : SpatialCell) (η : Ω → ℝ) (p : ℝ × Ω × ℝ) :=
  (Ioc (s:ℝ) t).indicator (fun _ => D.carrier.indicator (fun _ => η p.2.1) p.2.2) p.1

/-- All past square-integrable multipliers, with no tests outside [0,T]. -/
def Mixed (W : WhiteNoise P F) (H : SolutionField Ω) (T : ℝ≥0) (M : Ω → ℝ) : Prop :=
  ∀ (s t : ℝ≥0), s ≤ t → t ≤ T → ∀ (D : SpatialCell) (η : Ω → ℝ),
    Measurable[F s] η → MemLp η 2 P →
    (∫ ω, M ω * blockIntegral W D s t η ω ∂P) =
    ∫ p, zeroExtendField (timeWindow 0 T H) p * density s t D η p ∂volume.prod (P.prod volume)

theorem mixed_integral : Mixed W H T (predictableIntegral W (h.timeWindow 0 T) hf) := by
  intro s t hst _ D η ha hm
  let r := single hst D ha hm
  let I := predictableIntegral W (h.timeWindow 0 T) hf
  have he : inner ℝ I (r.value W) = inner ℝ (hf.toLp _) r.field := by
    unfold I predictableIntegral
    rw [← closureIntegral_grid W r,(closureIntegral W).inner_map_map]
    rfl
  have a : ⇑(r.value W) =ᵐ[P] blockIntegral W D s t η := by
    apply ((r.grid.memLp_integral r.data W).coeFn_toLp).trans
    exact ae_of_all _ fun ω => by
      change (∑ _ : Fin 1, ∑ _ : Fin 1, blockIntegral W D s t η ω) = _
      simp
  have b : ⇑r.field =ᵐ[volume.prod (P.prod volume)] density s t D η := by
    apply ((r.grid.field_memLp r.data).coeFn_toLp).trans
    exact ae_of_all _ fun p => by
      change (∑ _ : Fin 1, (Ioc (s:ℝ) (t:ℝ)).indicator (fun _ =>
        ∑ _ : Fin 1, D.carrier.indicator (fun _ => η p.2.1) p.2.2) p.1) = _
      simp [density]
  rw [L2.inner_def,L2.inner_def] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards [a] with ω hω
    simp only [Real.inner_apply,hω,I,mul_comm]
  · apply integral_congr_ae
    filter_upwards [b,hf.coeFn_toLp] with p hp he'
    simp only [Real.inner_apply,hp,he']

theorem norm_integral_energy :
    ‖predictableIntegral W (h.timeWindow 0 T) hf‖ ^ 2 = ∫ ω, realEnergy H T ω ∂P := by
  rw [norm_predictableIntegral, ← real_inner_self_eq_norm_sq,L2.inner_def]
  have hm : Measurable (pathEnergy H T) := (h.measurable_pathEnergy T).mono (F.le _) le_rfl
  have ht : (∫⁻ ω, pathEnergy H T ω ∂P) ≠ ∞ := by
    change (∫⁻ ω, windowEnergy H 0 T ω ∂P) ≠ ∞
    rw [h.windowEnergy_eq]
    exact (hasFiniteIntegral_iff_eNorm.mp
      ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf).hasFiniteIntegral).ne
  unfold realEnergy
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm ht)]
  change _ = (∫⁻ ω, windowEnergy H 0 T ω ∂P).toReal
  rw [h.windowEnergy_eq]
  refine Eq.trans (b:=∫ p, zeroExtendField (timeWindow 0 T H) p ^ 2 ∂volume.prod (P.prod volume)) ?_ ?_
  · apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with p hp
    simp [hp,sq]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    (hf.aestronglyMeasurable.pow 2)]
  simp only [Real.eNorm_eq_ofReal (sq_nonneg _)]

private theorem pair_grid_eq {I : Ω → ℝ} (hm : MemLp M 2 P) (hi : MemLp I 2 P)
    (hmix : Mixed W H T M) (hi' : Mixed W H T I)
    (r : GridRep P F) (ht : ∀ i, r.grid.right i ≤ T) :
    inner ℝ (hm.toLp M) (r.value W) = inner ℝ (hi.toLp I) (r.value W) := by
  have eq (X : Ω → ℝ) (hx : MemLp X 2 P) :
      inner ℝ (hx.toLp X) (r.value W) = ∫ ω, X ω * r.grid.integral r.data W ω ∂P := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hx.coeFn_toLp,(r.grid.memLp_integral r.data W).coeFn_toLp] with ω h₁ h₂
    change inner ℝ _ ((r.grid.memLp_integral r.data W).toLp _ ω) = _
    rw [Real.inner_apply,h₁,h₂,mul_comm]
  have split (X : Ω → ℝ) (hx : MemLp X 2 P) :
      (∫ ω, X ω * r.grid.integral r.data W ω ∂P) =
        ∑ i, ∑ j, ∫ ω, X ω * blockIntegral W ((r.data i).cell j)
          (r.grid.left i) (r.grid.right i) ((r.data i).coeff j) ω ∂P := by
    have hq (i j) : Integrable (fun ω => X ω * blockIntegral W ((r.data i).cell j)
        (r.grid.left i) (r.grid.right i) ((r.data i).coeff j) ω) P := hx.integrable_mul (blockIntegral_isometry W ((r.data i).cell j)
      (r.grid.ordered i) ((r.data i).measurable j) ((r.data i).squareIntegrable j)).1
    simp only [ElementaryGrid.integral,ElementarySlab.integral,Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hq i j))]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hq i j)
  rw [eq M hm,eq I hi,split M hm,split I hi]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact (hmix _ _ (r.grid.ordered i) (ht i) _ _ ((r.data i).measurable j)
    ((r.data i).squareIntegrable j)).trans
      (hi' _ _ (r.grid.ordered i) (ht i) _ _ ((r.data i).measurable j)
        ((r.data i).squareIntegrable j)).symm


/-- A pure second moment and the single-rectangle mixed tests characterize the
integral in L². The converging grids are supported in the same window. -/
theorem identify_window (hm : MemLp M 2 P)
    (he : (∫ ω, M ω ^ 2 ∂P) = ∫ ω, realEnergy H T ω ∂P)
    (hmix : Mixed W H T M) :
    M =ᵐ[P] (predictableIntegral W (h.timeWindow 0 T) hf : Ω → ℝ) := by
  let I := predictableIntegral W (h.timeWindow 0 T) hf
  let X := hm.toLp M
  have hx : ‖X‖^2 = ‖I‖^2 := by
    rw [show ‖I‖^2 = _ from norm_integral_energy W h hf,← he,← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with ω hw
    simp [X,hw,sq]
  obtain ⟨r,hr,hl⟩ := exists_window_grid_limit W (h.timeWindow 0 T) hf 0 T bot_le
  have heq : predictableIntegral W ((h.timeWindow 0 T).timeWindow 0 T)
      (timeWindow_memLp hf 0 T) = I := by
    unfold I
    congr 1
    exact Moments.window_eq H 0 T
  rw [heq] at hl
  have hip : inner ℝ X I = inner ℝ I I := by
    have hi := Lp.memLp I
    have hI : hi.toLp _ = I := by exact Lp.ext hi.coeFn_toLp
    apply (isClosed_eq (continuous_const.inner continuous_id') (continuous_const.inner continuous_id')).mem_of_tendsto hl
    apply Eventually.of_forall
    intro n
    have hh := pair_grid_eq W hm hi hmix (mixed_integral W h hf) (r n) (fun i => (hr n i).2)
    rw [hI] at hh
    exact hh
  rw [real_inner_self_eq_norm_sq] at hip
  have hzero : ‖X - I‖ ^ 2 = 0 := by rw [norm_sub_sq_real,hx,hip]; ring
  have e : X = I := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  exact hm.coeFn_toLp.symm.trans (ae_of_all _ fun ω => congrArg (fun Z : Lp ℝ 2 P => Z ω) e)

variable [F.IsRightContinuous] [F.IsComplete P]

theorem local_window (hl : LocallySquareIntegrable P H) :
    localIntegral W h hl T =ᵐ[P] (predictableIntegral W (h.timeWindow 0 T) hf : Ω → ℝ) := by
  have m : MemLp (zeroExtendField (stopField (fun _ => (T : WithTop ℝ≥0)) H)) 2
      (volume.prod (P.prod volume)) := by rw [stopField_const]; exact hf
  have eq := stopped_localIntegral_ae W h hl (isStoppingTime_const F T) m T
  have ht : integralUpTo W (h.stopField (isStoppingTime_const F T)) m T =
      predictableIntegral W (h.timeWindow 0 T) hf := by
    unfold integralUpTo
    congr 1
    rw [stopField_const,Moments.window_eq]
  rw [ht] at eq
  filter_upwards [eq] with ω hω
  rw [stoppedProcess_eq_of_le (τ:=fun _ : Ω => (T : WithTop ℝ≥0)) (ω:=ω) (i:=T) le_rfl] at hω
  exact hω

include hf in
theorem identify_local (hl : LocallySquareIntegrable P H) (hm : MemLp M 2 P)
    (he : (∫ ω, M ω ^ 2 ∂P) = ∫ ω, realEnergy H T ω ∂P)
    (hmix : Mixed W H T M) :
    M =ᵐ[P] localIntegral W h hl T :=
  (identify_window W h hf hm he hmix).trans (local_window W h hf hl).symm

end SheTheorem.JointLaw
