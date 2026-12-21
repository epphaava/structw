import Thesis.Syntax.«1_Expressions»
import Thesis.Syntax.«2_Derivatives»
import Thesis.Semantics.kLang.«1_StructuredWords»
import Thesis.Semantics.kLang.«9_NullabilityLaws»
import Thesis.Semantics.Lang.Helpers.«7_DerivativeLaws»

namespace Simp

open Expr
open kOperators
open kDerivatives
open kStructuredWords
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

theorem lblbStepCompl [DecidableEq α] (e₁ e₂ : Expr α n) : sem (↑₁e₁ - ↑₁e₂) ≐ sem (↑₁ (e₁ - e₂)) := by
  intro w; simp [sem, complement, lbStep, Operators.complement, Operators.lbStep]

theorem mmStepCompl [DecidableEq α] (e₁ e₂ : Expr α n) : sem (↑₂e₁ - ↑₂e₂) ≐ sem (↑₂ (e₁ - e₂)) := by
  intro w; rcases w with _ | ⟨_ | _, _, _⟩ | ⟨_ | _, _, _⟩ <;> simp [sem, complement, matchStep, Operators.complement, Operators.matchStep]

theorem lalaStepCompl [DecidableEq α] (e₁ e₂ : Expr α n) : sem (↑₃e₁ - ↑₃e₂) ≐ sem (↑₃(e₁ - e₂)) := by
  intro w; rcases w with _ | ⟨_, _, _⟩ | ⟨_, _ | _, _⟩ <;> simp [sem, complement, laStep, Operators.complement, Operators.laStep]

-- concat

theorem mlbStepConcat [DecidableEq α] (e₁ e₂ : Expr α n) : sem (↑₂e₁ • ↑₁e₂) ≐ sem (↑₂(e₁ • e₂)) := by
  intro w
  rcases w with ⟨lb, main, la⟩ | ⟨_ | mc, main, la⟩ | ⟨_ | mc, lac, la⟩ <;>
    simp [sem, concat, matchStep, Operators.concat, Operators.matchStep, lbStep, Operators.lbStep, Operators.wc]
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
      · exact ⟨_, hx, _, hy, .inl ⟨p, s, hm, rfl, rfl⟩⟩
      · cases m₁ with
        | zero => simp at hx
        | succ k => exact ⟨_, hx, _, hy, .inr ⟨k, m₂, by omega, rfl, rfl⟩⟩
    · rintro ⟨x, hx, y, hy, ⟨p, s, hm, rfl, rfl⟩ | ⟨m₁, m₂, hm, rfl, rfl⟩⟩
      · exact ⟨.middle (mc + 1) _ _, hx, _, hy, .inl ⟨p, s, hm, rfl, rfl⟩⟩
      · exact ⟨.right (m₁ + 1) m₂ _, hx, _, hy, .inr ⟨m₁ + 1, m₂, by omega, rfl, rfl⟩⟩
  · rintro x hx y hy a b hab rfl
    obtain rfl : a = 0 := by omega
    simp at hx
  · constructor
    · rintro ⟨x, hx, y, hy, m₁, m₂, hm, rfl, rfl⟩
      cases m₁ with
      | zero => simp at hx
      | succ k => exact ⟨_, hx, _, hy, k, m₂, by omega, rfl, rfl⟩
    · rintro ⟨x, hx, y, hy, m₁, m₂, hm, rfl, rfl⟩
      exact ⟨.right (m₁ + 1) _ _, hx, _, hy, m₁ + 1, m₂, by omega, rfl, rfl⟩

theorem mmStepConcat [DecidableEq α] (e₁ e₂ : Expr α n) : sem (↑₂e₁ • ↑₂e₂) ≐ sem (↑₂(↑₁e₁ • ↑₂e₂)) := by
  intro w
  exact mlbStepConcat (↑₁e₁) (↑₂e₂) w

theorem mlaStepConcat [DecidableEq α] (e₁ e₂ : Expr α n) : sem (↑₂e₁ • ↑₃e₂) ≐ sem (↑₂(↑₁e₁ • ↑₃e₂)) := by
  intro w
  exact mlbStepConcat (↑₁e₁) (↑₃e₂) w

theorem lalaStepConcat [DecidableEq α] (e₁ e₂ : Expr α n) : sem (↑₃e₁ • ↑₃e₂) ≐ sem (↑₃(e₁ • e₂)) := by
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


-- star

theorem starBaseUnit [DecidableEq α] (e₁ e₂ : Expr α n) : sem ((Expr.star e₁ I) • e₂) ≐ sem (Expr.star e₁ e₂) := by
  have key : ∀ u, Operators.star_help (sem e₁).1 I u →
      (match u with | .right _ lac _ => lac ≤ n | _ => True) →
      Operators.star_help (sem e₁).1 (I : kLang α n).1 u := by
    intro u hu
    induction hu with
    | inUnit b hb =>
      intro hp
      refine .inUnit b ⟨?_, hb⟩
      rcases b with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨mc, lac, _⟩
      · simp [StructuredWords.word_steps]
      · exact hb.elim
      · simp [Operators.unit] at hb
        simp [StructuredWords.word_steps]
        omega
    | inConcat x y z hx _ hwc ih =>
      intro hp
      refine .inConcat x y z hx (ih ?_) hwc
      rcases z with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
      · obtain ⟨_, _, _, rfl, rfl⟩ := hwc
        trivial
      · rcases hwc with ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
        · trivial
        · trivial
      · obtain ⟨_, _, _, rfl, rfl⟩ := hwc
        exact hp
  intro w
  refine (Iff.trans ?_ (DerLawsHelpers.star_unit_concat (sem e₂).1 (sem e₁).1 w).symm)
  constructor
  · rintro ⟨u, v, hu, hv, huv⟩
    exact ⟨u, v, Operators.star_help.rec (motive := fun u _ => Operators.star_help (sem e₁).1 Operators.unit u)
      (fun b hb => .inUnit b hb.2) (fun x y z hx _ hwc ih => .inConcat x y z hx ih hwc) hu, hv, huv⟩
  · rintro ⟨u, v, hu, hv, huv⟩
    refine ⟨u, v, key u hu ?_, hv, huv⟩
    have hb := (sem e₂).2 v hv
    rcases w with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
    · obtain ⟨_, _, _, rfl, rfl⟩ := huv
      trivial
    · rcases huv with ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
      · trivial
      · simpa [StructuredWords.word_steps] using hb
    · obtain ⟨_, _, _, rfl, rfl⟩ := huv
      simpa [StructuredWords.word_steps] using hb
