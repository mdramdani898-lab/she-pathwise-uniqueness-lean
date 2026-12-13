module
public import SheTheorem.WeakExistence.PathGrid

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw
open Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {Y : Ω → FieldPath}

abbrev Observation := FieldPath × (ℕ → ℝ)

def observations (Y : Ω → FieldPath) (W : WhiteNoise P F) (A : ℕ → NoiseSet) (ω : Ω) :
    Observation := (Y ω,fun i => W.value (A i) ω)

theorem observations_meas (hy : Measurable Y) (W : WhiteNoise P F) (A : ℕ → NoiseSet) :
    Measurable (observations Y W A) :=
  hy.prodMk (Measurable.of_eval fun i => W.measurable (A i))


variable {Ξ : Type*} [m' : MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 m'} {U : WhiteNoise Q G} {Z : Ξ → FieldPath}

/-- The exact information about the copies supplied by reconstructed_joint. -/
structure Copy (W : WhiteNoise P F) (Y : Ω → FieldPath)
    (U : WhiteNoise Q G) (Z : Ξ → FieldPath) : Prop where
  src : PredictableField F (readPath Y)
  dst : PredictableField G (readPath Z)
  law : ∀ A, P.map (observations Y W A) = Q.map (observations Z U A)

theorem Copy.paths (h : Copy W Y U Z) : P.map Y = Q.map Z := by
  let A := fun _ : ℕ => (dictionary 0).rectangle 0 0
  have he := congrArg (Measure.map Prod.fst) (h.law A)
  rw [Measure.map_map measurable_fst (observations_meas (measurable_path h.src) W A),
    Measure.map_map measurable_fst (observations_meas (measurable_path h.dst) U A)] at he
  exact he

variable {μ : Measure FieldPath} [IsProbabilityMeasure μ] (a : ℕ → GridRep μ pathF)

/-- Index all rectangles used by one deterministic sequence of approximants. -/
abbrev addresses := Σ n : ℕ, Σ i : Fin (a n).count, Fin ((a n).data i).count

def address : addresses a → ℕ := (Countable.exists_injective_nat (addresses a)).choose

def boxes : ℕ → NoiseSet :=
  Function.extend (address a) (fun p => (((a p.1).data p.2.1).cell p.2.2).rectangle
    ((a p.1).grid.left p.2.1) ((a p.1).grid.right p.2.1))
    (fun _ => (dictionary 0).rectangle 0 0)

def simpleValue (n : ℕ) (z : Observation) : ℝ :=
  ∑ i, ∑ j, ((a n).data i).coeff j z.1 * z.2 (address a ⟨n,i,j⟩)

omit [IsProbabilityMeasure μ] in
theorem simpleValue_meas (n) : Measurable (simpleValue a n) := by
  apply Finset.measurable_fun_sum
  intro i _
  apply Finset.measurable_fun_sum
  intro j _
  exact ((((a n).data i).measurable j).mono (pathF.le _) le_rfl |>.comp measurable_fst).mul
    ((measurable_pi_apply _).comp measurable_snd)

variable [F.IsRightContinuous] [G.IsRightContinuous]

theorem simpleValue_limit {H : SolutionField FieldPath} (W : WhiteNoise P F)
    (hy : PredictableField F (readPath Y)) (hp : MeasurePreserving Y P μ)
    (hm : MemLp (zeroExtendField H) 2 (volume.prod (μ.prod volume)))
    (h : PredictableField F (pullField Y H))
    (hm' : MemLp (zeroExtendField (pullField Y H)) 2 (volume.prod (P.prod volume)))
    (ha : Tendsto (fun n => (a n).field) atTop (𝓝 (hm.toLp _))) :
    TendstoInMeasure P (fun n => simpleValue a n ∘ observations Y W (boxes a)) atTop
      (predictableIntegral W h hm') := by
  apply (tendstoInMeasure_of_tendsto_Lp (grid_limit W hy hp hm h hm' ha)).congr_left
  intro n
  let b := pullGrid hy hp (a n)
  apply ((b.grid.memLp_integral b.data W).coeFn_toLp).trans
  refine ae_of_all _ fun ω => ?_
  have hi : Function.Injective (address a) := (Countable.exists_injective_nat (addresses a)).choose_spec
  simp only [b,pullGrid,ElementaryGrid.integral,ElementarySlab.integral,blockIntegral,
    simpleValue,observations,Function.comp_apply,boxes]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hi.extend_apply]

variable {H : SolutionField FieldPath}

/-- Transfer the joint law of a whole path and an actual Walsh integral.
No white noise or stochastic integral on the canonical path space is needed. -/
theorem Copy.walsh (h : Copy W Y U Z)
    (hh : PredictableField pathF H)
    (hy : PredictableField F (pullField Y H)) (hz : PredictableField G (pullField Z H))
    (hm : MemLp (zeroExtendField (pullField Y H)) 2 (volume.prod (P.prod volume)))
    (hn : MemLp (zeroExtendField (pullField Z H)) 2 (volume.prod (Q.prod volume))) :
    P.map (fun ω => (Y ω,predictableIntegral W hy hm ω)) =
    Q.map (fun u => (Z u,predictableIntegral U hz hn u)) := by
  let ν := P.map Y
  have my := measurable_path h.src
  have mz := measurable_path h.dst
  have : IsProbabilityMeasure ν := ⟨by simp [ν,Measure.map_apply my]⟩
  have mp : MeasurePreserving Y P ν := ⟨my,rfl⟩
  have mq : MeasurePreserving Z Q ν := ⟨mz,h.paths.symm⟩
  have hd := (plane_mem mp hh).mpr hm
  have hc := hh.mem_closure hd
  change hd.toLp _ ∈ closure (Set.range (GridRep.field (P:=ν) (F:=pathF))) at hc
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hc
  choose r hr using hu
  have hl : Tendsto (fun n => (r n).field) atTop (𝓝 (hd.toLp _)) := by simpa only [hr] using ht
  have h₁ := observations_meas my W (boxes r)
  have h₂ := observations_meas mz U (boxes r)
  have he := map_pair_eq_of_common_approximants h₁ h₂ (h.law _) (simpleValue_meas r)
    (simpleValue_limit r W h.src mp hd hy hm hl) (simpleValue_limit r U h.dst mq hd hz hn hl)
  let g := fun z : Observation × ℝ => (z.1.1,z.2)
  have mg : Measurable g := measurable_fst.fst.prodMk measurable_snd
  have hi := congrArg (Measure.map g) he
  rw [Measure.map_map mg (h₁.prodMk (Lp.stronglyMeasurable _).measurable),
    Measure.map_map mg (h₂.prodMk (Lp.stronglyMeasurable _).measurable)] at hi
  exact hi

end SheTheorem.JointLaw
