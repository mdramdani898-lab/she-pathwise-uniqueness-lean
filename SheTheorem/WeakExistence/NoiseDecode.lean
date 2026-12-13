module
public import SheTheorem.WeakExistence.NoiseDictionary

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw
open Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)

def pastN (s : ℝ≥0) (u : NoisePaths) : NoisePaths :=
  fun i => ⟨fun t => u i (min t s),(u i).continuous.comp (continuous_id'.min continuous_const)⟩

def after (s : ℝ≥0) (u : NoisePaths) : NoisePaths :=
  fun i => ⟨fun t => u i (max t s) - u i s,
    ((u i).continuous.comp (continuous_id'.max continuous_const)).sub continuous_const⟩

def past (s : ℝ≥0) (z : State) : State :=
  (⟨fun t => z.1 (min t s),z.1.continuous.comp (continuous_id'.min continuous_const)⟩,pastN s z.2)

theorem continuous_pastN (s : ℝ≥0) : Continuous (pastN s) := by
  apply continuous_pi
  intro i
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ((continuous_apply i).comp continuous_fst).eval (continuous_snd.min continuous_const)

theorem continuous_past (s : ℝ≥0) : Continuous (past s) := by
  refine Continuous.prodMk ?_ ((continuous_pastN s).comp continuous_snd)
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_fst.fst.eval (continuous_snd.min continuous_const)

theorem continuous_after : Continuous (fun p : ℝ≥0 × NoisePaths => after p.1 p.2) := by
  apply continuous_pi
  intro i
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hc : Continuous (fun p : (ℝ≥0 × NoisePaths) × ℝ≥0 => p.1.2 i) :=
    (continuous_apply i).comp continuous_fst.snd
  exact (hc.eval (continuous_snd.max continuous_fst.fst)).sub (hc.eval continuous_fst.fst)

theorem after_cont (s : ℝ≥0) : Continuous (after s) :=
  continuous_after.comp (continuous_const.prodMk continuous_id')

abbrev code := noiseCoordinates W dictionary

theorem code_increment (i : ℕ) {s t : ℝ≥0} (h : s ≤ t) :
    ∀ᵐ ω ∂P, code W ω i t - code W ω i s = W.value ((dictionary i).rectangle s t) ω := by
  filter_upwards [globalNoise_ae W (dictionary i) t,globalNoise_ae W (dictionary i) s,
    W.rectangle_split_ae (dictionary i) (s:=0) bot_le h] with ω ht hs he
  change globalNoise _ _ ω t - globalNoise _ _ ω s = _
  rw [ht,hs,WhiteNoise.cumulative,WhiteNoise.cumulative,he,add_sub_cancel_left]

private theorem eval_meas (i : ℕ) (t : ℝ≥0) :
    Measurable (fun z : NoisePaths => z i t) :=
  (continuous_eval_const t |>.comp (continuous_apply i)).measurable

theorem read_all (A : NoiseSet) : Reads W (code W) A.carrier := by
  refine read_window 0 (fun n => n) (fun i j h => Nat.cast_le.mpr h) ?_ A ?_
  · intro n i u _ hu
    exact ⟨_,rfl,fun z => z i n - z i u,(eval_meas i n).sub (eval_meas i u),
      code_increment W i hu⟩
  intro p hp he
  obtain ⟨n,hn⟩ := exists_nat_gt p.1
  exact ⟨lt_of_le_of_ne (A.nonnegTime p hp) (Ne.symm he),n,by simpa using hn.le⟩

theorem read_past (s : ℝ≥0) (A : NoiseSet) (ha : ∀ p ∈ A.carrier, p.1 ≤ (s:ℝ)) :
    Reads W (pastN s ∘ code W) A.carrier := by
  refine read_window 0 (fun _ => s) monotone_const ?_ A
    (fun p hp he => ⟨lt_of_le_of_ne (A.nonnegTime p hp) (Ne.symm he),0,ha p hp⟩)
  intro n i u _ hu
  refine ⟨_,rfl,fun z => z i s - z i u,(eval_meas i s).sub (eval_meas i u),?_⟩
  simpa only [pastN,Function.comp_apply,ContinuousMap.coe_mk,min_self,min_eq_left hu]
    using code_increment W i hu

theorem read_future (s : ℝ≥0) (A : NoiseSet) (ha : ∀ p ∈ A.carrier, (s:ℝ) < p.1) :
    Reads W (after s ∘ code W) A.carrier := by
  refine read_window s (fun n => n) (fun i j h => Nat.cast_le.mpr h) ?_ A ?_
  · intro n i u hs hu
    refine ⟨_,rfl,fun z => z i n - z i u,(eval_meas i n).sub (eval_meas i u),?_⟩
    simpa only [after,Function.comp_apply,ContinuousMap.coe_mk,max_eq_left (hs.trans hu),
      max_eq_left hs,sub_sub_sub_cancel_right] using code_increment W i hu
  intro p hp _
  obtain ⟨n,hn⟩ := exists_nat_gt p.1
  exact ⟨ha p hp,n,by simpa using hn.le⟩

def decode (A : NoiseSet) := (read_all W A).get.choose

theorem decode_measurable (A : NoiseSet) : Measurable (decode W A) :=
  (read_all W A).get.choose_spec.1

theorem decode_ae (A : NoiseSet) : (decode W A ∘ code W) =ᵐ[P] W.value A :=
  (read_all W A).get.choose_spec.2

end SheTheorem.JointLaw
