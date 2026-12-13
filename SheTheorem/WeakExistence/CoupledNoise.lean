module
public import SheTheorem.WeakExistence.NoiseLimit

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw
open Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)

abbrev Sample := NullMeasurableSpace ℝ (samplingLaw : Measure ℝ)
def sample : Measure Sample := (samplingLaw : Measure ℝ).completion
instance sample_complete : sample.IsComplete := by unfold sample; infer_instance
instance sample_probability : IsProbabilityMeasure sample :=
  ⟨show (samplingLaw : Measure ℝ) univ = 1 from measure_univ⟩

/-- The usual completion changes neither the sample points nor Borel joint laws. -/
def onSample {E : Type*} (X : ℝ → E) : Sample → E := fun ω => X ω

theorem onSample_meas {E : Type*} [MeasurableSpace E] {X : ℝ → E} (hx : Measurable X) :
    Measurable (onSample X) := (hx.nullMeasurable (μ:=(samplingLaw : Measure ℝ))).measurable'

theorem onSample_law {E : Type*} [MeasurableSpace E] {X : ℝ → E} (hx : Measurable X) :
    sample.map (onSample X) = (samplingLaw : Measure ℝ).map X := by
  ext s hs
  rw [Measure.map_apply (onSample_meas hx) hs,Measure.map_apply hx hs]
  rfl

variable [F.IsComplete P]
variable {Ξ : Type*} [m' : MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {X : Ξ → State} {Y : Ω → FieldPath} {W}

theorem matched_pair (hx : Measurable X) (hy : PredictableField F (readPath Y))
    (he : Q.map X = P.map (fun ω => (Y ω,code W ω))) :
    Compatible Q X ∧ SameNoise W Q (fun ω => (X ω).2) := by
  have hn := noiseCoordinates_measurable W dictionary
  have hm := (measurable_path hy).prodMk hn
  refine ⟨(compatible_source W hy).transfer hm hx he,?_⟩
  change Q.map (Prod.snd ∘ X) = _
  rw [← Measure.map_map measurable_snd hx,he,Measure.map_map measurable_snd hm]
  rfl

/-- The joint laws transfer not only the dictionary but every fixed countable
list of noise observations, together with the entire solution path. -/
theorem reconstructed_joint [Q.IsComplete] (hx : Measurable X) (hy : Measurable Y)
    (he : Q.map X = P.map (fun ω => (Y ω,code W ω)))
    (h : SameNoise W Q (fun ω => (X ω).2)) (hi : Compatible Q X)
    {ι : Type} [Countable ι] (A : ι → NoiseSet) :
    Q.map (fun ω => ((X ω).1,fun i => (reconstruct hx h hi).value (A i) ω)) =
      P.map (fun ω => (Y ω,fun i => W.value (A i) ω)) := by
  let g (z : State) := (z.1,fun i => decode W (A i) z.2)
  have hg : Measurable g := measurable_fst.prodMk (Measurable.of_eval fun i =>
    (decode_measurable W (A i)).comp measurable_snd)
  change Q.map (g ∘ X) = _
  rw [← Measure.map_map hg hx,he,Measure.map_map hg (hy.prodMk
    (noiseCoordinates_measurable W dictionary))]
  apply Measure.map_congr
  filter_upwards [ae_all_iff.mpr fun i => decode_ae W (A i)] with ω hw
  exact Prod.ext rfl (funext hw)

variable {b σ : Coefficient} {γ : ℝ}

/-- Each pair has its own usual joint history on the same completed probability
space. No independence from the histories of *other* copies is required.
Compatibility of the limit comes from joint convergence, not the noise marginal. -/
theorem coupled_noise_decoded [F.IsRightContinuous] (W : WhiteNoise P F)
    (h : ConditionHAt b σ γ) (hb : Measurable b) (hs : Measurable σ)
    (φ : StateMollifier) (f : CTem) :
    ∃ (Y : ℕ → Ω → FieldPath) (k : ℕ → ℕ) (Z : ℕ → Sample → State) (X : Sample → State)
      (hz : ∀ n, Measurable (Z n)) (hx : Measurable X),
      (∀ T, FamilyAt b σ φ W f T (fun n => readPath (Y n))) ∧ StrictMono k ∧
      (∀ n, sample.map (Z n) = P.map (fun ω => (Y (k n+1) ω,code W ω))) ∧
      (∀ᵐ u ∂sample, Tendsto (fun n => Z n u) atTop (𝓝 (X u))) ∧
      (∀ n, Compatible sample (Z n)) ∧ Compatible sample X ∧
      (∀ n, PredictableField (usual sample (hz n)) (readPath (fun u => (Z n u).1))) ∧
      PredictableField (usual sample hx) (readPath (fun u => (X u).1)) ∧
      ∃ (R : ∀ n, WhiteNoise sample (usual sample (hz n)))
        (U : WhiteNoise sample (usual sample hx)),
        (∀ n, code (R n) =ᵐ[sample] fun u => (Z n u).2) ∧
        (code U =ᵐ[sample] fun u => (X u).2) ∧
        (∀ n (A : ℕ → NoiseSet),
          sample.map (fun u => ((Z n u).1,fun i => (R n).value (A i) u)) =
            P.map (fun ω => (Y (k n+1) ω,fun i => W.value (A i) ω))) ∧
        (∀ A : NoiseSet, Tendsto (fun n => rv (R n) A) atTop (𝓝 (rv U A))) ∧
        (∀ᵐ u ∂sample, (∀ n, (Z n u).1 0 = f) ∧ (X u).1 0 = f) ∧
        SameNoise W sample (fun u => (X u).2) ∧
        (∀ A u, U.value A u = decode W A (X u).2) ∧
        ∀ s, U.naturalFiltration s =
          ⨅ t > s, aug sample (MeasurableSpace.comap (fun u => pastN t (X u).2) inferInstance) := by
  obtain ⟨Y,μ,ν,k,Z,X,hv,_,hμ,hk,_,hν,hz,hx,hl,hl',ha,_⟩ :=
    regularized_coupling W h hb hs φ f dictionary
  let V (n : ℕ) := onSample (Z n)
  let B := onSample X
  have hm (n) : Measurable (V n) := onSample_meas (hz n)
  have hm' : Measurable B := onSample_meas hx
  have he (n) : sample.map (V n) = P.map (fun ω => (Y (k n+1) ω,code W ω)) :=
    (onSample_law (hz n)).trans ((hl n).trans (hμ (k n)))
  have hp (n) := (hv 0).predictable (k n+1) (Nat.succ_pos _)
  have ht : ∀ᵐ u ∂sample, Tendsto (fun n => V n u) atTop (𝓝 (B u)) := ha
  have hi (n) := (matched_pair (hm n) (hp n) (he n)).1
  have hn (n) := (matched_pair (hm n) (hp n) (he n)).2
  have hc := Compatible.limit hm hm' ht hi
  have hd : SameNoise W sample (fun u => (B u).2) := by
    change sample.map (Prod.snd ∘ B) = _
    rw [← Measure.map_map measurable_snd hm',show sample.map B = _ from
      (onSample_law hx).trans hl']
    exact hν
  exact ⟨Y,k,V,B,hm,hm',hv,hk,he,ht,hi,hc,fun n => field_predictable (hm n),
    field_predictable hm',fun n => reconstruct (hm n) (hn n) (hi n),reconstruct hm' hd hc,
    fun n => reconstructed_code (hm n) (hn n) (hi n),reconstructed_code hm' hd hc,
    fun n A => reconstructed_joint (hm n) (measurable_path (hp n)) (he n) (hn n) (hi n) A,
    reconstruct_limit hm hm' ht hn hd hi hc,
    initial_limit (W:=W) (Y:=fun n => Y (k n+1)) hm (fun n => measurable_path (hp n))
      (noiseCoordinates_measurable W dictionary) he ht
      (fun n ω => CTem.ext (fun x => (hv 0).start _ (Nat.succ_pos (k n)) ω x)),
    hd,fun _ _ => rfl,natural_reconstructed hm' hd hc⟩

theorem coupled_noise [F.IsRightContinuous] (W : WhiteNoise P F)
    (h : ConditionHAt b σ γ) (hb : Measurable b) (hs : Measurable σ)
    (φ : StateMollifier) (f : CTem) :
    ∃ (Y : ℕ → Ω → FieldPath) (k : ℕ → ℕ) (Z : ℕ → Sample → State) (X : Sample → State)
      (hz : ∀ n, Measurable (Z n)) (hx : Measurable X),
      (∀ T, FamilyAt b σ φ W f T (fun n => readPath (Y n))) ∧ StrictMono k ∧
      (∀ n, sample.map (Z n) = P.map (fun ω => (Y (k n+1) ω,code W ω))) ∧
      (∀ᵐ u ∂sample, Tendsto (fun n => Z n u) atTop (𝓝 (X u))) ∧
      (∀ n, Compatible sample (Z n)) ∧ Compatible sample X ∧
      (∀ n, PredictableField (usual sample (hz n)) (readPath (fun u => (Z n u).1))) ∧
      PredictableField (usual sample hx) (readPath (fun u => (X u).1)) ∧
      ∃ (R : ∀ n, WhiteNoise sample (usual sample (hz n)))
        (U : WhiteNoise sample (usual sample hx)),
        (∀ n, code (R n) =ᵐ[sample] fun u => (Z n u).2) ∧
        (code U =ᵐ[sample] fun u => (X u).2) ∧
        (∀ n (A : ℕ → NoiseSet),
          sample.map (fun u => ((Z n u).1,fun i => (R n).value (A i) u)) =
            P.map (fun ω => (Y (k n+1) ω,fun i => W.value (A i) ω))) ∧
        (∀ A : NoiseSet, Tendsto (fun n => rv (R n) A) atTop (𝓝 (rv U A))) ∧
        (∀ᵐ u ∂sample, (∀ n, (Z n u).1 0 = f) ∧ (X u).1 0 = f) ∧
        ∀ s, U.naturalFiltration s =
          ⨅ t > s, aug sample (MeasurableSpace.comap (fun u => pastN t (X u).2) inferInstance) := by
  obtain ⟨Y,k,Z,X,hz,hx,hf,hk,he,ht,hi,hc,hp,hp',R,U,hr,hu,hl,hn,h0,_,_,hs'⟩ :=
    coupled_noise_decoded W h hb hs φ f
  exact ⟨Y,k,Z,X,hz,hx,hf,hk,he,ht,hi,hc,hp,hp',R,U,hr,hu,hl,hn,h0,hs'⟩

end SheTheorem.JointLaw
