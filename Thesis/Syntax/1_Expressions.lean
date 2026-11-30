import Thesis.Semantics.kLang.«1_StructuredWords»
import Thesis.Semantics.kLang.«2_Operators»

namespace SRegex

open StructuredWords
open kStructuredWords
open kOperators


-- Definition 4.1.1 (Regular Exprestepsion syntax).
structure Steps where
  m  : Nat := 0
  la : Nat := 0
deriving Repr, DecidableEq

namespace Steps

def zeroSteps : Steps := {}

def addSteps (s₁ s₂ : Steps) : Steps := ⟨s₁.m + s₂.m, s₁.la + s₂.la⟩

def lbStep (ss : List Steps) : List Steps := ss.filter (λ s => s.m = 0 ∧ s.la = 0)
prefix:max "↑₁" => lbStep

def mStepSingle (s : Steps) : Steps := {s with m := s.m.succ}
def mStep (ss : List Steps) : List Steps := (ss.filter (·.la = 0)).map mStepSingle
prefix:max "↑₂" => mStep


def laStepSingle (s : Steps) : Steps := {s with la := s.la.succ}
def laStep (ss : List Steps) : List Steps := ss.map laStepSingle
prefix:max "↑₃" => laStep

def stepsSum (s : Steps) : Nat := .add s.m s.la

def maxSum : List Steps → Nat
  | [] => 0
  | s :: ss => max (Steps.stepsSum s) (maxSum ss)

end Steps

open Steps
inductive SRegex (α : Type) : Nat →  Type
| empty {n} : SRegex α n
| unit {n} : (ss : List Steps) → (∀ s ∈ ss, s.stepsSum ≤ n) → SRegex α n
| top {n} : (ss : List Steps) → (∀ s ∈ ss, s.stepsSum ≤ n) → SRegex α n
| symbol {n} : α → (ss : List Steps) → (∀ s ∈ ss, s.stepsSum ≤ n) → SRegex α n
| plus : SRegex α n → SRegex α n → SRegex α n
| intersection : SRegex α n → SRegex α n → SRegex α n
| complement : SRegex α n → SRegex α n → SRegex α n
| mult : SRegex α n → SRegex α n → SRegex α n
| star : SRegex α n → SRegex α n → SRegex α n
| la : SRegex α n → SRegex α n
| lb : SRegex α n → SRegex α n

notation "∅" => SRegex.empty
notation "I" => SRegex.unit
notation "T" => SRegex.top
prefix:max "#" => SRegex.symbol
infixr:30 " + " => SRegex.plus
infixl:55 " & " => SRegex.intersection
infixl:30 " -" => SRegex.complement
infixr:60 " • " => SRegex.mult
postfix:max "*" => SRegex.star
prefix:max "◁" => SRegex.lb
prefix:max "▷" => SRegex.la

def sem.steps (s : Steps) (hs : s.stepsSum ≤ n) (l : kLang α 0) : kLang α n := ⟨λ w =>
  match w with
  | .left lb main la => s.m = 0 ∧ s.la = 0 ∧ l (.left lb main la)
  | .middle mc main la => s.la = 0 ∧ s.m = mc ∧ l (.middle 0 main la)
  | .right mc lac la => s.m = mc ∧ s.la = lac ∧ l (.right 0 0 la),
  λ w h => by
  match w with
  | .left .. => simp [word_steps]
  | .middle .. | .right .. =>
    obtain ⟨h₁, h₂, _⟩ := h
    simp [word_steps, stepsSum] at hs ⊢
    omega⟩

def sem.atom (ss : List Steps) (hss : ∀ s ∈ ss, s.stepsSum ≤ n) (l : kLang α 0) : kLang α n :=
  ⟨λ w => ∃ s, ∃ h : s ∈ ss, steps s (hss s h) l w,
   λ w ⟨s, h, hw⟩ => (steps s (hss s h) l).2 w hw⟩

def sem [DecidableEq α] (r : SRegex α n): kLang α n :=
  match r with
  | .empty => ∅
  | .unit ss h => sem.atom ss h I
  | .top ss h => sem.atom ss h T
  | .symbol a ss h => sem.atom ss h (#a)
  | .plus r₁ r₂ => sem r₁ ∪ sem r₂
  | .intersection r₁ r₂ => sem r₁ ∩ sem r₂
  | .complement r₁ r₂ => sem r₁ - sem r₂
  | .mult r₁ r₂ => sem r₁ • sem r₂
  | .star r b => star (sem r) (sem b)
  | .lb r => ◁ (sem r)
  | .la r => ▷ (sem r)

end SRegex
