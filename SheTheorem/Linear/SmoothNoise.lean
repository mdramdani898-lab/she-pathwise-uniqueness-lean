module
public import SheTheorem.Linear.SmoothVersion
public import SheTheorem.Linear.SmoothColumns
public import SheTheorem.Linear.FixedPoint

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear.Smooth
open WeightedConvolution HilbertIntegral

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a : ℝ}
  (W : WhiteNoise P F) (ε : ℝ≥0) (β : Multiplier F s t) (Y Z : Trial P F s t a)
  (ha : 0 < a) (hr : r ∈ Icc s t)

open scoped Classical in
def site (r : ℝ≥0) (x : ℝ) : Lp ℝ 2 P :=
  if hd : HeatDomain P (β.mul Y) s r x then value W ε
    ((β.predictable Y).heatIntegrand s r x) ((heatDomain_iff_memLp (β.predictable Y)).mp hd)
  else 0

theorem domain (β : Multiplier F s t) (Y : Trial P F s t a)
    (ha : 0 < a) (hr : r ∈ Icc s t) :
    ∀ᵐ x ∂spatialMeasure a, HeatDomain P (β.mul Y) s r x :=
  (withDensity_absolutelyContinuous volume _).ae_le
    (ae_domain (β.predictable Y) ha.le (β.finite Y ha hr))

theorem original :
    Columns (Linear.noise W β Y ha hr) (site W 0 β Y r) := by
  obtain ⟨V,hV⟩ := exists_version W (β.predictable Y) s
  refine ⟨_,hV.convolution_rows ha.le (β.finite Y ha hr),?_⟩
  filter_upwards [domain β Y ha hr] with x hx
  rw [site,dite_eq_left hx,value_zero]
  exact hV.agrees _ _ hx

theorem site_le (r : ℝ≥0) (x : ℝ) :
    ‖site W ε β Y r x‖ ≤ ‖site W 0 β Y r x‖ := by
  unfold site
  split
  · rw [value_zero]
    exact value_norm W ε _ _
  exact le_rfl

theorem site_limit (r : ℝ≥0) (x : ℝ) :
    Tendsto (fun δ => site W δ β Y r x) (𝓝 0) (𝓝 (site W 0 β Y r x)) := by
  by_cases hd : HeatDomain P (β.mul Y) s r x
  · simp only [site,dite_eq_left hd,value_zero]
    exact value_limit W _ _
  simp [site,hd]

def version := (predictable_sites W ε (β.predictable Y) s t).choose

include ha in
theorem version_agrees (h : s < r) (hu : r ≤ t) :
    ∀ᵐ x ∂spatialMeasure a, (fun ω => version W ε β Y r ω x) =ᵐ[P]
      (site W ε β Y r x : Ω → ℝ) := by
  filter_upwards [domain β Y ha (r := r) ⟨h.le,hu⟩] with x hx
  rw [site,dite_eq_left hx]
  exact ((predictable_sites W ε (β.predictable Y) s t).choose_spec.2
    ⟨(r,x),hx⟩ ⟨bot_le.trans_lt h,hu⟩).symm

include ha in
theorem version_rows (h : s < r) (hu : r ≤ t) :
    ∃ X : State P a, Rows (version W ε β Y r) X := by
  have hm := (predictable_sites W ε (β.predictable Y) s t).choose_spec.1
  exact (original W β Y ha ⟨h.le,hu⟩).lift ha
    ((measurable_field hm).comp (measurable_const.prodMk measurable_id))
    (version_agrees W ε β Y ha h hu) (Eventually.of_forall (site_le W ε β Y r))

/-- Tε in (5). At the initial time the old time window is empty. -/
def noise (ha : 0 < a) (hr : r ∈ Icc s t) : State P a :=
  if h : s < r then (version_rows W ε β Y ha h hr.2).choose else 0

theorem noise_rows (h : s < r) : Rows (version W ε β Y r) (noise W ε β Y ha hr) := by
  rw [noise,dite_eq_left h]
  exact (version_rows W ε β Y ha h hr.2).choose_spec

theorem columns (h : s < r) : Columns (noise W ε β Y ha hr) (site W ε β Y r) :=
  ⟨_,noise_rows W ε β Y ha hr h,version_agrees W ε β Y ha h hr.2⟩

theorem noise_le : ‖noise W ε β Y ha hr‖ ≤ ‖Linear.noise W β Y ha hr‖ := by
  by_cases h : s < r
  · exact (columns W ε β Y ha hr h).le (original W β Y ha hr) ha
      (Eventually.of_forall (site_le W ε β Y r))
  simp [noise,h]

theorem noise_sub_le :
    ‖noise W ε β Y ha hr - noise W ε β Z ha hr‖ ≤ ‖Linear.noise W β (Y.diff Z) ha hr‖ := by
  by_cases h : s < r
  · rw [← Linear.noise_diff]
    apply ((columns W ε β Y ha hr h).sub (columns W ε β Z ha hr h)).le
      ((original W β Y ha hr).sub (original W β Z ha hr)) ha
    filter_upwards [domain β Y ha hr,domain β Z ha hr] with x hy hz
    simp only [Pi.sub_apply,site,dite_eq_left hy,dite_eq_left hz,value_zero,← dist_eq_norm]
    exact value_dist W ε _ _ _ _
  simp [noise,h]

/-- Strong convergence at each fixed time for an arbitrary fixed trial field. -/
theorem noise_limit :
    Tendsto (fun δ => noise W δ β Y ha hr) (𝓝 0) (𝓝 (Linear.noise W β Y ha hr)) := by
  rcases hr.1.eq_or_lt with e|h
  · subst r; simp [noise]
    exact (Linear.noise_start W β Y ha hr.2).symm
  exact (original W β Y ha hr).limit ha (fun δ => columns W δ β Y ha hr h)
    (fun δ => Eventually.of_forall (site_le W δ β Y r))
    (Eventually.of_forall (site_limit W β Y r))

end SheTheorem.Linear.Smooth
