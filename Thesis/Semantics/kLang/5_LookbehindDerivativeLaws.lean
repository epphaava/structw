import Thesis.Semantics.kLang.«1_StructuredWords»
import Thesis.Semantics.kLang.«2_Operators»
import Thesis.Semantics.kLang.«3_Derivatives»
import Thesis.Semantics.Lang.«3_Derivatives»
import Thesis.Semantics.Lang.«5_LookbehindDerivativeLaws»


namespace kderLBLaws

open StructuredWords
open kStructuredWords
open kOperators
open kDerivatives
--open Derivatives
open derLBLaws

-- Proposition 3.4.1 (Derivative laws for structured languages).

theorem derLB_empty (a : α) : derLB a (∅ : kLang α n) ≐ (∅ : kLang α (n.succ)) := by
  exact derLBLaws.derLB_empty a

theorem derLB_unit (a : α) : derLB a (I : kLang α n) ≐ (I₁ : kLang α (n.succ)) := by
  intro w
  match w with
  | .left _ _ _ => simp [kDerivatives.derLB, Derivatives.derLB, kOperators.unit, kOperators.unit₁, Operators.unit, Operators.union, Operators.unit₁, Operators.unit₂, Word.word_steps]
  | .middle mcount _ _ => cases mcount <;> simp [kDerivatives.derLB, Derivatives.derLB, kOperators.unit, kOperators.unit₁, Operators.unit, Operators.union, Operators.unit₁, Operators.unit₂, toList, Word.word_steps]
  | .right mcount lacount _ => cases mcount <;> cases lacount <;> simp [kDerivatives.derLB, Derivatives.derLB, kOperators.unit, kOperators.unit₁, Operators.unit, Operators.union, Operators.unit₁, Operators.unit₂, Word.word_steps]

theorem derLB_top (a : α) : derLB a (T : kLang α n) ≐ (I₁ • T : kLang α (n.succ)) := by
  intro w
  show Derivatives.derLB a (fun w => w.word_steps ≤ n) w ↔
    Operators.concat (fun w => w.word_steps ≤ n + 1 ∧ Operators.unit₁ w) (fun w => w.word_steps ≤ n + 1) w
  match w with
  | .left lb main la =>
    simp [Derivatives.derLB, Operators.concat, Word.word_steps]
    exact ⟨.left lb [] (main ++ la), ⟨by simp, by simp [Operators.unit₁]⟩, .left (lb.1, lb.2 ++ []) main la, by simp, [], main, by simp⟩
  | .middle mc main la =>
    cases mc with
    | zero =>
      simp [Derivatives.derLB, Operators.concat, Word.word_steps]
      exact ⟨.right 0 0 _, by simp [Operators.unit₁], .middle 0 main la, by simp, Or.inr ⟨0, 0, rfl, rfl, rfl⟩⟩
    | succ mc =>
      simp [Derivatives.derLB, Operators.concat]
      rintro x _ hx y _ (⟨_, _, _, rfl, _⟩ | ⟨m₁, m₂, h, rfl, rfl⟩)
      · simp [Operators.unit₁] at hx
      · cases m₁ <;> cases m₂ <;> simp [Operators.unit₁] at *
  | .right mc lac la =>
    cases mc with
    | zero =>
      cases lac with
      | zero =>
        simp [Derivatives.derLB, Operators.concat, Word.word_steps]
        exact ⟨.right 0 0 la, by simp [Operators.unit₁], .right 0 0 la, by simp, 0, 0, rfl, rfl, rfl⟩
      | succ lac =>
        simp [Derivatives.derLB, Operators.concat]
        rintro x _ hx y _ ⟨m₁, m₂, _, rfl, rfl⟩
        cases m₁ <;> simp [Operators.unit₁] at hx
    | succ mc =>
      simp [Derivatives.derLB, Operators.concat]
      rintro x _ hx y _ ⟨m₁, m₂, h, rfl, rfl⟩
      cases m₁ <;> cases m₂ <;> simp [Operators.unit₁] at *


theorem derLB_symb (a b : α) : derLB b (#a : kLang α n) ≐ (#a : kLang α (n.succ)) := by
  exact derLBLaws.derLB_symb a b

theorem derLB_union (a : α) (k l : kLang α n) : derLB a (k ∪ l) ≐ derLB a k ∪ derLB a l := by
  exact derLBLaws.derLB_union a k.1 l.1

theorem derLB_intersection (a : α) (k l : kLang α n): derLB a (k ∩ l) ≐ (derLB a k) ∩ (derLB a l) := by
  exact derLBLaws.derLB_intersection a k.1 l.1

theorem derLB_complement (a : α) (k l : kLang α n): derLB a (k - l) ≐ ((derLB a k) - (derLB a l)) := by
  exact derLBLaws.derLB_complement a k.1 l.1

theorem derLB_concat (a : α) (k l : kLang α n) : derLB a (k • l) ≐ derLB a k • derLB a l := by
  exact derLBLaws.derLB_concat a k.1 l.1

theorem derLB_star (a : α) (l base : kLang α n) : derLB a (star l base) ≐ star (derLB a l) (derLB a base) := by
  exact derLBLaws.derLB_star a l.1 base.1

theorem derLB_lb (a : α) (l : kLang α n) : derLB a (◁ l) ≐ ◁ (der a l) := by
  intro w
  match w with
  | .left lb [] la => simp [kDerivatives.derLB, Derivatives.derLB, lookbehind, kDerivatives.der, Derivatives.der]
  | .right 0 mc la => cases mc <;> simp [kDerivatives.derLB, Derivatives.derLB, lookbehind, kDerivatives.der, Derivatives.der]
  | .left _ (_ :: _) _ | .middle 0 .. | .middle (_ + 1) .. | .right (_ + 1) .. => simp [kDerivatives.derLB, Derivatives.derLB, lookbehind, kDerivatives.der, Derivatives.der, toList]

theorem derLB_la (a : α) (l : kLang α n) : derLB a (▷ l) ≐ ▷ (derLB a l) := by
  exact derLBLaws.derLB_la a l.1

theorem derLB_matchStep (a : α) (l : kLang α n) : derLB a (↑₂ l) ≐ (∅ : kLang α (n + 2)) := by
  exact derLBLaws.derLB_matchStep a l.1

theorem derLB_laStep (a : α) (l : kLang α n) : derLB a (↑₃ l) ≐ (∅ : kLang α (n + 2)) := by
  exact derLBLaws.derLB_LAStep a l.1

end kderLBLaws
