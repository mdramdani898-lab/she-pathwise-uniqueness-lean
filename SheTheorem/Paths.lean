module

public import Mathlib.Order.Filter.CountableInter

/-! # Equality and initial values of random field paths

The filter argument specializes to the almost-everywhere filter of the chosen law.
Time, space and state remain independent of a particular noise representation.
-/

@[expose] public section

open Filter

namespace SheTheorem

variable {Ω Time Space Value : Type*}

/-- Fields agree on a single event at every time and every spatial point. -/
def PathsAgree (lawFilter : Filter Ω) (u v : Time → Ω → Space → Value) : Prop :=
  ∀ᶠ ω in lawFilter, ∀ t x, u t ω x = v t ω x

/-- The spatial slice at the initial time equals one deterministic function on a single event. -/
def HasInitialValue (lawFilter : Filter Ω) (u : Time → Ω → Space → Value)
    (initialTime : Time) (initialValue : Space → Value) : Prop :=
  ∀ᶠ ω in lawFilter, ∀ x, u initialTime ω x = initialValue x

variable {lawFilter : Filter Ω} {u v : Time → Ω → Space → Value}

theorem pathsAgree_iff : PathsAgree lawFilter u v ↔
    (fun ω t => u t ω) =ᶠ[lawFilter] (fun ω t => v t ω) :=
  ⟨fun h => h.mono fun _ he => funext fun t => funext (he t),
   fun h => h.mono fun _ he t x => congrFun (congrFun he t) x⟩

theorem PathsAgree.hasInitialValue (h : PathsAgree lawFilter u v)
    {t : Time} {f : Space → Value} (hu : HasInitialValue lawFilter u t f) :
    HasInitialValue lawFilter v t f :=
  (h.and hu).mono fun _ ⟨he, hi⟩ x => (he t x).symm.trans (hi x)

/-- Assemble the single event on which all observed time slices agree.
The later continuity argument extends these observations to all times. -/
theorem agreeOnCountableTimes {ι : Type*} [Countable ι] [CountableInterFilter lawFilter]
    (times : ι → Time) (h : ∀ i, ∀ᶠ ω in lawFilter, u (times i) ω = v (times i) ω) :
    ∀ᶠ ω in lawFilter, ∀ i x, u (times i) ω x = v (times i) ω x :=
  (eventually_countable_forall.2 h).mono fun _ he i x => congrFun (he i) x

end SheTheorem
