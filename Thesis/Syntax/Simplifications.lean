import Thesis.Syntax.«1_Expressions»
import Thesis.Syntax.«2_Derivatives»
import Thesis.Semantics.kLang.«9_NullabilityLaws»

namespace Simp

open Expr
open kOperators
open kDerivatives
open kNullabilityLaws
open ExprDerivatives



-- bools
theorem mStepUnion [DecidableEq α] (e₁ e₂ : Expr α n) : sem (↑₂e₁ + ↑₂e₂) ≐ sem (↑₂ (e₁ + e₂)) := by
  intro w; rcases w with _ | ⟨_ | _, _, _⟩ | ⟨_ | _, _, _⟩ <;> simp [sem, union, matchStep, Operators.union, Operators.matchStep]

theorem laStepUnion [DecidableEq α] (e₁ e₂ : Expr α n) : sem (↑₃e₁ + ↑₃e₂) ≐ sem (↑₃(e₁ + e₂)) := by
  intro w; rcases w with _ | ⟨_, _, _⟩ | ⟨_, _ | _, _⟩ <;> simp [sem, union, laStep, Operators.union, Operators.laStep]

theorem mStepInter [DecidableEq α] (e₁ e₂ : Expr α n) : sem (↑₂e₁ & ↑₂e₂) ≐ sem (↑₂ (e₁ & e₂)) := by
  intro w; rcases w with _ | ⟨_ | _, _, _⟩ | ⟨_ | _, _, _⟩ <;> simp [sem, intersection, matchStep, Operators.intersection, Operators.matchStep]

theorem laStepInter [DecidableEq α] (e₁ e₂ : Expr α n) : sem (↑₃e₁ & ↑₃e₂) ≐ sem (↑₃(e₁ & e₂)) := by
  intro w; rcases w with _ | ⟨_, _, _⟩ | ⟨_, _ | _, _⟩ <;> simp [sem, intersection, laStep, Operators.intersection, Operators.laStep]

theorem mStepCompl [DecidableEq α] (e₁ e₂ : Expr α n) : sem (↑₂e₁ - ↑₂e₂) ≐ sem (↑₂ (e₁ - e₂)) := by
  intro w; rcases w with _ | ⟨_ | _, _, _⟩ | ⟨_ | _, _, _⟩ <;> simp [sem, complement, matchStep, Operators.complement, Operators.matchStep]

theorem laStepCompl [DecidableEq α] (e₁ e₂ : Expr α n) : sem (↑₃e₁ - ↑₃e₂) ≐ sem (↑₃(e₁ - e₂)) := by
  intro w; rcases w with _ | ⟨_, _, _⟩ | ⟨_, _ | _, _⟩ <;> simp [sem, complement, laStep, Operators.complement, Operators.laStep]



-- concat
theorem mStepConcat [DecidableEq α] (e₁ : Expr α n) (e₂ : Expr α n.succ) (e₂' : Expr α n) (h : sem e₂ ≐ sem e₂') :
    sem (↑₂e₁ • e₂) ≐ sem (↑₂(e₁ • e₂')) := by
  intro w
  rcases w with ⟨lb, main, la⟩ | ⟨_ | mc, main, la⟩ | ⟨_ | mc, lac, la⟩ <;>
    simp [sem, concat, matchStep, Operators.concat, Operators.matchStep, Operators.wc]
  · rintro x hx y hy p s hm rfl
    simp at hx
  · rintro x hx y hy
    constructor
    · rintro p s hm rfl
      simp at hx
    · rintro rfl
      simp at hx
  · constructor
    · rintro ⟨x, hx, y, hy, ⟨p, s, hm, rfl, rfl⟩ | ⟨m₁, m₂, hm, rfl, rfl⟩⟩
      · exact ⟨_, hx, _, (h _).1 hy, .inl ⟨p, s, hm, rfl, rfl⟩⟩
      · cases m₁ with
        | zero => simp at hx
        | succ k => exact ⟨_, hx, _, (h _).1 hy, .inr ⟨k, m₂, by omega, rfl, rfl⟩⟩
    · rintro ⟨x, hx, y, hy, ⟨p, s, hm, rfl, rfl⟩ | ⟨m₁, m₂, hm, rfl, rfl⟩⟩
      · exact ⟨.middle (mc + 1) _ _, hx, _, (h _).2 hy, .inl ⟨p, s, hm, rfl, rfl⟩⟩
      · exact ⟨.right (m₁ + 1) m₂ _, hx, _, (h _).2 hy, .inr ⟨m₁ + 1, m₂, by omega, rfl, rfl⟩⟩
  · rintro x hx y hy a b hab rfl
    obtain rfl : a = 0 := by omega
    simp at hx
  · constructor
    · rintro ⟨x, hx, y, hy, m₁, m₂, hm, rfl, rfl⟩
      cases m₁ with
      | zero => simp at hx
      | succ k => exact ⟨_, hx, _, (h _).1 hy, k, m₂, by omega, rfl, rfl⟩
    · rintro ⟨x, hx, y, hy, m₁, m₂, hm, rfl, rfl⟩
      exact ⟨.right (m₁ + 1) _ _, hx, _, (h _).2 hy, m₁ + 1, m₂, by omega, rfl, rfl⟩

theorem laStepConcat [DecidableEq α] (e₁ e₂ : Expr α n) : sem (↑₃e₁ • ↑₃e₂) ≐ sem (↑₃(e₁ • e₂)) := by
  intro w
  rcases w with ⟨lb, main, la⟩ | ⟨mc, main, la⟩ | ⟨mc, _ | lac, la⟩ <;>
    simp [sem, concat, laStep, Operators.concat, Operators.laStep, Operators.wc]
  · rintro x hx y hy p s hm rfl rfl
    simp at hy
  · rintro x hx y hy
    constructor
    · rintro p s hm rfl rfl
      simp at hy
    · rintro a b hab rfl rfl
      simp at hy
  · rintro x hx y hy a b hab rfl rfl
    simp at hy
  · constructor
    · rintro ⟨x, hx, y, hy, m₁, m₂, hm, rfl, rfl⟩
      exact ⟨_, hx, _, hy, m₁, m₂, hm, rfl, rfl⟩
    · rintro ⟨x, hx, y, hy, m₁, m₂, hm, rfl, rfl⟩
      exact ⟨.right m₁ (m₂ + (lac + 1)) _, hx, .right m₂ (lac + 1) _, hy, m₁, m₂, hm, rfl, rfl⟩
