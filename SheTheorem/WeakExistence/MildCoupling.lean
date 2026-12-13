module
public import SheTheorem.WeakExistence.MildCopy
public import SheTheorem.WeakExistence.LocalCopy
public import SheTheorem.TestDomain

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SheTheorem.JointLaw
open Picard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {Y : Ω → FieldPath}

variable {Ξ : Type*} [m' : MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 m'} {U : WhiteNoise Q G} {Z : Ξ → FieldPath}

variable {b σ : Coefficient} {γ : ℝ} {f : CTem} {φ : StateMollifier}

/-- A fixed regularization satisfies (H) with exponent 1. Its Lipschitz constant
may depend on the index. Uniform estimates use the original growth bound. -/
theorem condition_regularized (h : ConditionHAt b σ γ) (hs : Measurable σ)
    (φ : StateMollifier) {n : ℕ} (hn : 0 < n) : ConditionH b (regularizeState φ σ n) := by
  refine ⟨1,by norm_num,fun T => ?_⟩
  obtain ⟨C,L,K,a,r,hT⟩ := h.2 T
  let D := C * (1 + (n : ℝ)) * ∫ v, |deriv (φ.scaled n) v|
  have hd : 0 ≤ D := mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _)
  refine ⟨3*C,L,⟨D,hd⟩,0,0,?_,hT.drift,?_⟩
  · intro t ht x z
    push_cast
    nlinarith [hT.growth t ht x z,hT.regularized_growth φ hs hn ht x z,abs_nonneg (σ (t,x,z)),
      mul_nonneg C.coe_nonneg (abs_nonneg z)]
  · intro t ht x z w _
    simp only [NNReal.coe_zero,zero_mul,Real.exp_zero,mul_one,Real.rpow_zero,Real.rpow_one]
    exact hT.regularized_lipschitz φ hs hn ht x z w

theorem path_tempered (P : Measure Ω) (Y : Ω → FieldPath) : TemperedPaths P (readPath Y) :=
  ae_of_all _ fun ω => ⟨Y ω,(Y ω).continuous,fun _ _ => rfl⟩

variable [F.IsRightContinuous] [G.IsRightContinuous] [F.IsComplete P] [G.IsComplete Q]

/-- Actual test integrals share the joint path law, with localization on
both spaces. The assertion is for each fixed time and test. -/
theorem Copy.test_law (h : Copy W Y U Z) (hs : Measurable σ)
    (hH : ConditionH b σ) (ψ : SmoothTest) (t : ℝ≥0) :
    P.map (fun ω => (Y ω,localIntegral W (h.src.testedDiffusion hs ψ)
      (testedDiffusion_localL2 hH (path_tempered P Y) ψ) t ω)) =
    Q.map (fun u => (Z u,localIntegral U (h.dst.testedDiffusion hs ψ)
      (testedDiffusion_localL2 hH (path_tempered Q Z) ψ) t u)) :=
  h.local_law (canonical_predictable.testedDiffusion hs ψ) (h.src.testedDiffusion hs ψ)
    (h.dst.testedDiffusion hs ψ) (testedDiffusion_localL2 hH (path_tempered P Y) ψ)
    (testedDiffusion_localL2 hH (path_tempered Q Z) ψ) t

/-- The data produced by the Skorokhod construction, before identification
of the limiting equation. -/
structure Coupling (W : WhiteNoise P F) (b σ : Coefficient) (φ : StateMollifier) (f : CTem) where
  source : ℕ → Ω → FieldPath
  k : ℕ → ℕ
  approx : ℕ → Sample → State
  limit : Sample → State
  ma : ∀ n, Measurable (approx n)
  ml : Measurable limit
  family : ∀ T, FamilyAt b σ φ W f T (fun n => readPath (source n))
  strict : StrictMono k
  conv : ∀ᵐ u ∂sample, Tendsto (fun n => approx n u) atTop (𝓝 (limit u))
  predictable : PredictableField (usual sample ml) (readPath (fun u => (limit u).1))
  R : ∀ n, WhiteNoise sample (usual sample (ma n))
  noise : WhiteNoise sample (usual sample ml)
  copy : ∀ n, Copy W (source (k n+1)) (R n) (fun u => (approx n u).1)
  noise_limit : ∀ A, Tendsto (fun n => rv (R n) A) atTop (𝓝 (rv noise A))
  start : ∀ᵐ u ∂sample, (∀ n, (approx n u).1 0 = f) ∧ (limit u).1 0 = f

theorem coupling_exists (W : WhiteNoise P F) (h : ConditionHAt b σ γ)
    (hb : Measurable b) (hs : Measurable σ) (φ : StateMollifier) (f : CTem) :
    Nonempty (Coupling W b σ φ f) := by
  obtain ⟨Y,k,V,B,hv,hB,hf,hk,_,ht,_,_,ha,hp,R,N,_,_,hl,hn,h0,_⟩ :=
    coupled_noise W h hb hs φ f
  exact ⟨⟨Y,k,V,B,hv,hB,hf,hk,ht,hp,R,N,fun n =>
    ⟨(hf 0).predictable _ (Nat.succ_pos _),ha n,fun A => (hl n A).symm⟩,hn,h0⟩⟩

namespace Coupling
variable (c : Coupling W b σ φ f)
abbrev index (n : ℕ) := c.k n + 1
abbrev path (n : ℕ) (u : Sample) := (c.approx n u).1
abbrev target (u : Sample) := (c.limit u).1

omit [F.IsComplete P] in
theorem mild (hb : Measurable b) (hs : Measurable σ) (n : ℕ) (T : ℝ≥0) :
    FieldMild b (regularizeState φ σ (c.index n)) (c.R n) f T (readPath (c.path n)) :=
  (c.copy n).mild hb (measurable_regularizeState φ hs _) ((c.family T).equation _ (Nat.succ_pos _))

theorem test_law (h : ConditionHAt b σ γ) (hs : Measurable σ)
    (n : ℕ) (ψ : SmoothTest) (t : ℝ≥0) :
    let e := c.copy n
    let hm := measurable_regularizeState φ hs (c.index n)
    let hc := condition_regularized h hs φ (Nat.succ_pos (c.k n))
    let Y := c.source (c.index n)
    P.map (fun ω => (Y ω,localIntegral W (e.src.testedDiffusion hm ψ)
      (testedDiffusion_localL2 hc (path_tempered P Y) ψ) t ω)) =
    sample.map (fun u => (c.path n u,localIntegral (c.R n) (e.dst.testedDiffusion hm ψ)
      (testedDiffusion_localL2 hc (path_tempered sample (c.path n)) ψ) t u)) :=
  (c.copy n).test_law (measurable_regularizeState φ hs _)
    (condition_regularized h hs φ (Nat.succ_pos _)) ψ t

end Coupling
end SheTheorem.JointLaw
