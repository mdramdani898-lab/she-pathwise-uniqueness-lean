module
public import SheTheorem.Linear.ErrorEnergy

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.Linear
open WeightedConvolution

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {s t r : ℝ≥0} {a : ℝ}

/-- Absolute data retain exactly the same multiplier (including its sign). -/
def Data.absolute (D : Data P F s t a) : Data P F s t a where
  positive := D.positive
  initial := |D.initial|
  past := by
    have hc : Continuous (fun x : Space a => |x|) := continuous_id.sup continuous_id.neg
    have h : AEStronglyMeasurable[F s] (fun ω => |D.initial ω|) P :=
      hc.comp_aestronglyMeasurable D.past
    exact h.congr (Lp.coeFn_abs D.initial).symm
  forcing q ω x := |D.forcing q ω x|
  pred := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact continuous_abs.measurable.comp D.pred
  rows q := |D.rows q|
  repr := by
    filter_upwards [D.repr] with q hq
    filter_upwards [hq,Lp.coeFn_abs (D.rows q.toNNReal)] with ω hw he
    rw [he]
    exact (Lp.coeFn_abs (D.rows q.toNNReal ω)).trans (hw.mono fun _ h => congrArg (fun x : ℝ => |x|) h)
  energy := D.energy.abs
  β := D.β

/-- Subtract initial values and forcing, keeping the left multiplier.
The solution rule below checks equality of the two multipliers. -/
def Data.diff (D E : Data P F s t a) : Data P F s t a where
  positive := D.positive
  initial := D.initial - E.initial
  past := (D.past.sub E.past).congr (Lp.coeFn_sub _ _).symm
  forcing := subField D.forcing E.forcing
  pred := predSub D.pred E.pred
  rows q := D.rows q - E.rows q
  repr := by
    filter_upwards [D.repr,E.repr] with q hq hq'
    filter_upwards [hq,hq',Lp.coeFn_sub (D.rows q.toNNReal) (E.rows q.toNNReal)] with ω hw hw' he
    rw [he,Pi.sub_apply]
    exact (Lp.coeFn_sub _ _).trans (hw.sub hw')
  energy := D.energy.sub E.energy
  β := D.β

def Data.plus (D E : Data P F s t a) := D.diff ((E.diff E).diff E)
def Trial.plus (Y Z : Trial P F s t a) := Y.diff ((Z.diff Z).diff Z)

@[simp] theorem Trial.plus_state (Y Z : Trial P F s t a) (q : ℝ≥0) :
    (Y.plus Z).state q = Y.state q + Z.state q := by
  simp only [Trial.plus,Trial.diff,sub_self,zero_sub,sub_neg_eq_add]

@[simp] theorem Data.plus_initial (D E : Data P F s t a) :
    (D.plus E).initial = D.initial + E.initial := by
  simp only [Data.plus,Data.diff,sub_self,zero_sub,sub_neg_eq_add]

@[simp] theorem Data.plus_rows (D E : Data P F s t a) (q : ℝ≥0) :
    (D.plus E).rows q = D.rows q + E.rows q := by
  simp only [Data.plus,Data.diff,sub_self,zero_sub,sub_neg_eq_add]

/-- Positivity of the data in the precise Hilbert classes of the equation. -/
def Data.Nonnegative (D : Data P F s t a) : Prop :=
  0 ≤ D.initial ∧ ∀ᵐ q ∂volume.restrict (Ioc (s:ℝ) (t:ℝ)), 0 ≤ D.rows q.toNNReal

theorem Data.signed_nonnegative (D : Data P F s t a) :
    (D.absolute.diff D).Nonnegative ∧
    (D.absolute.plus D).Nonnegative := by
  have hm (x : State P a) : 0 ≤ |x| - x := sub_nonneg.mpr (le_abs_self _)
  have hp (x : State P a) : 0 ≤ |x| - (x - x - x) := by
    rw [sub_self,zero_sub]
    exact sub_nonneg.mpr (neg_le_abs _)
  exact ⟨⟨hm _,Eventually.of_forall fun _ => hm _⟩,⟨hp _,Eventually.of_forall fun _ => hp _⟩⟩

/-- The fixed-time positive cone is closed in the actual weighted state
space, also for a nonseparable underlying sample space. -/
theorem nonnegative_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {Z : ι → State P a} {X : State P a} (hz : Tendsto Z l (nhds X))
    (hn : ∀ᶠ i in l, 0 ≤ Z i) : 0 ≤ X :=
  (isClosed_Ici (a := (0 : State P a))).mem_of_tendsto hz hn

variable [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {D E : Data P F s t a} {Y Z : Trial P F s t a}

theorem Solves.diff (hy : Solves W D Y) (hz : Solves W E Z) (he : D.β = E.β) :
    Solves W (D.diff E) (Y.diff Z) := by
  apply solves_iff.mpr
  intro q hq
  have hd : drift D.positive.le (D.diff E).rows s q =
      drift D.positive.le D.rows s q - drift E.positive.le E.rows s q := by
    unfold drift
    rw [← integral_sub (hy q hq).1 (hz q hq).1]
    apply integral_congr_ae
    filter_upwards [] with u
    exact map_sub (evolve P D.positive.le (q-u.toNNReal)) _ _
  change Y.state q - Z.state q = _
  rw [(hy q hq).2,(hz q hq).2,step,step,step,hd]
  change _ = evolve P D.positive.le (q-s) (D.initial-E.initial) +
    (_ - _) + noise W D.β (Y.diff Z) D.positive hq
  rw [map_sub,← noise_diff,← he]
  abel

/-- The two signed comparison equations on the same white noise. Neither
equation's positivity is assumed here. -/
theorem Solves.signed (hy : Solves W D Y) (hz : Solves W D.absolute Z) :
    Solves W (D.absolute.diff D) (Z.diff Y) ∧
    Solves W (D.absolute.plus D) (Z.plus Y) :=
  ⟨hz.diff hy rfl,hz.diff ((hy.diff hy rfl).diff hy rfl) rfl⟩

end SheTheorem.Linear
