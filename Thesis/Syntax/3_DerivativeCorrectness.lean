import Thesis.Syntax.«1_Expressions»
import Thesis.Syntax.«2_Derivatives»
import Thesis.Syntax.Helpers.«3_DerivativeCorrectness»
import Thesis.Semantics.kLang.«3_Derivatives»
import Thesis.Semantics.kLang.«5_LookbehindDerivativeLaws»
import Thesis.Semantics.kLang.«6_LookaheadDerivativeLaws»
import Thesis.Semantics.kLang.«7_DerivativeLaws»

namespace DerCorrect

open Expr
open ExprDerivatives

open kderLaws
open derLBLaws
open derLALaws
open StructuredWords
open kStructuredWords
open kOperators
open DerCorrectHelpers
open kDerivatives
open Steps

mutual

theorem der_correct {α} [DecidableEq α] (a : α) (r : Expr α n) : der a (sem r) ≐ sem (D a r) := by
  intro w
  match r with
  | .empty => exact derLaws.der_empty a w
  | .unit => exact der_unit a w
  | .unit₁ =>
    simp only [D, Expr.sem]
    rcases w with ⟨_, _, _⟩ | ⟨_ | _, _, _⟩ | ⟨_ | _, _ | _ | _, _⟩ <;> simp [kDerivatives.der, Derivatives.der, kOperators.unit₁, Operators.unit₁, kOperators.empty, Operators.empty, Word.word_steps, toList]
  | .unit₂ =>
    simp only [D, Expr.sem]
    rcases w with ⟨_, _, _⟩ | ⟨_ | _, _, _⟩ | ⟨_ | _, _ | _ | _, _⟩ <;> simp [kDerivatives.der, Derivatives.der, kOperators.unit₂, Operators.unit₂, kOperators.empty, Operators.empty, Word.word_steps, toList]
  --| .top => exact der_top a w
  | .symbol b =>
    by_cases h : a = b
    · simp only [D, if_pos h]
      exact der_symb_match b a h.symm w
    · simp only [D, if_neg h]
      exact der_symb_no_match b a (Ne.symm h) w
  | .plus r₁ r₂ => exact (der_union a _ _ w).trans (or_congr (der_correct a r₁ w) (der_correct a r₂ w))
  | .intersection r₁ r₂ => exact (der_intersection a _ _ w).trans (and_congr (der_correct a r₁ w) (der_correct a r₂ w))
  | .complement r₁ r₂ => exact (der_complement a _ _ w).trans (and_congr (der_correct a r₁ w) (not_congr (der_correct a r₂ w)))
  | .mult r₁ r₂ =>
    refine (der_concat a (sem r₁) (sem r₂) w).trans ?_
    constructor
    · rintro (⟨x, y, hx, hy, hc⟩ | ⟨x, y, hx, hy, hc⟩)
      · exact Or.inl ⟨x, y, (der_correct a r₁ x).mp hx, (derLB_correct a r₂ y).mp hy, hc⟩
      · exact Or.inr ⟨x, y, (derLA_correct a r₁ x).mp hx, (der_correct a r₂ y).mp hy, hc⟩
    · rintro (⟨x, y, hx, hy, hc⟩ | ⟨x, y, hx, hy, hc⟩)
      · exact Or.inl ⟨x, y, (der_correct a r₁ x).mpr hx, (derLB_correct a r₂ y).mpr hy, hc⟩
      · exact Or.inr ⟨x, y, (derLA_correct a r₁ x).mpr hx, (der_correct a r₂ y).mpr hy, hc⟩
  | .star r b =>
    refine (der_star a (sem r) (sem b) w).trans ?_
    have hb : (der a (sem b) ∪ (der a (sem r) • star (derLB a (sem r)) (derLB a (sem b)))) ≐
        (sem (D a b) ∪ (sem (D a r) • star (sem (DLB a r)) (sem (DLB a b)))) :=
      λ y => or_congr (der_correct a b y)
        (concat_congr (der_correct a r) (star_congr (derLB_correct a r) (derLB_correct a b)) y)
    exact concat_congr (star_congr (derLA_correct a r) (λ _ => Iff.rfl)) hb w
  | .lb r => exact der_lb a (sem r) w
  | .la r => exact der_la a (sem r) w
  --| .lbStep r => exact der_correct a r w
  | .mStep r =>
    refine (der_matchStep a (sem r) w).trans ?_
    match w with
    | .left _ _ _ => exact Iff.rfl
    | .middle 0 _ _ => exact Iff.rfl
    | .middle (m + 1) main la => exact der_correct a r (.middle m main la)
    | .right 0 _ _ => exact Iff.rfl
    | .right (m + 1) lac la => exact der_correct a r (.right m lac la)
  | .laStep r => exact der_laStep a (sem r) w

theorem derLB_correct {α} [DecidableEq α] (a : α) (r : Expr α n): derLB a (sem r) ≐ sem (DLB a r) := by
  intro w
  match r with
  | .empty => exact derLB_empty a w
  | .unit => exact kderLBLaws.derLB_unit a w
  | .unit₁ =>
    simp only [DLB, Expr.sem]
    rcases w with ⟨_, _, _⟩ | ⟨_ | _, _, _⟩ | ⟨_ | _, _ | _ | _, _⟩ <;> simp [kDerivatives.derLB, Derivatives.derLB, kOperators.unit₁, Operators.unit₁, Word.word_steps, toList]
  | .unit₂ =>
    simp only [DLB, Expr.sem]
    rcases w with ⟨_, _, _⟩ | ⟨_ | _, _, _⟩ | ⟨_ | _, _ | _ | _, _⟩ <;> simp [kDerivatives.derLB, Derivatives.derLB, kOperators.unit₂, Operators.unit₂, kOperators.empty, Operators.empty, Word.word_steps, toList]
  --| .top => exact kderLBLaws.derLB_top a w
  | .symbol b => exact kderLBLaws.derLB_symb b a w
  | .plus r₁ r₂ => exact (derLB_union a _ _ w).trans (or_congr (derLB_correct a r₁ w) (derLB_correct a r₂ w))
  | .intersection r₁ r₂ => exact (derLB_intersection a _ _ w).trans (and_congr (derLB_correct a r₁ w) (derLB_correct a r₂ w))
  | .complement r₁ r₂ => exact (derLB_complement a _ _ w).trans (and_congr (derLB_correct a r₁ w) (not_congr (derLB_correct a r₂ w)))
  | .mult r₁ r₂ =>
    refine (derLB_concat a (sem r₁).val (sem r₂).val w).trans ?_
    constructor
    . intro ⟨x, y, hx, hy, hc⟩; exact ⟨x, y, ((derLB_correct a r₁) x).mp hx, ((derLB_correct a r₂) y).mp hy, hc⟩
    . intro ⟨x, y, hx, hy, hc⟩; exact ⟨x, y, ((derLB_correct a r₁) x).mpr hx, ((derLB_correct a r₂) y).mpr hy, hc⟩
  | .star r b => exact (derLB_star a (sem r).val (sem b).val w).trans (star_congr (derLB_correct a r) (derLB_correct a b) w)
  | .lb r =>
    refine (kderLBLaws.derLB_lb a (sem r) w).trans ?_
    match w with
    | .left _ [] _ | .right 0 _ _ => simp only [DLB, Expr.sem, lookbehind]; exact der_correct a r _
    | .left _ (_ :: _) _ | .middle _ _ _ | .right (_ + 1) _ _ => exact Iff.rfl
  | .la r =>
    refine (derLB_la a (sem r).val w).trans ?_
    match w with
    | .left lb [] la => exact derLB_correct a r (.left lb la [])
    | .right 0 lac [] => exact derLB_correct a r (.right lac 0 [])
    | .right 0 lac (z :: zs) => exact derLB_correct a r (.middle lac (z, zs) [])
    | .left _ (_ :: _) _ | .middle _ _ _ | .right (_ + 1) _ _ => simp [Expr.sem, DLB, lookahead, Operators.lookahead]
  --| .lbStep r => exact derLB_correct a r w
  | .mStep r => exact kderLBLaws.derLB_matchStep a (sem r) w
  | .laStep r => exact kderLBLaws.derLB_laStep a (sem r) w

theorem derLA_correct {α} [DecidableEq α] (a : α) (r : Expr α n) : derLA a (sem r) ≐ sem (DLA a r) := by
  intro w
  match r with
  | .empty => exact derLA_empty a w
  | .unit => exact kderLALaws.derLA_unit a w
  | .unit₁ =>
    simp only [DLA, Expr.sem]
    rcases w with ⟨_, _, _⟩ | ⟨_ | _, _, _⟩ | ⟨_ | _, _ | _ | _, _⟩ <;> simp [kDerivatives.derLA, Derivatives.derLA, kOperators.unit₁, Operators.unit₁, kOperators.laStep, Operators.laStep, Word.word_steps]
  | .unit₂ =>
    simp only [DLA, Expr.sem]
    rcases w with ⟨_, _, _⟩ | ⟨_ | _, _, _⟩ | ⟨_ | _, _ | _ | _, _⟩ <;> simp [kDerivatives.derLA, Derivatives.derLA, kOperators.unit₂, Operators.unit₂, kOperators.laStep, Operators.laStep, Word.word_steps]
  --| .top => exact kderLALaws.derLA_top a w
  | .symbol b => exact kderLALaws.derLA_symb b a w
  | .plus r₁ r₂ => exact (derLA_union a _ _ w).trans (or_congr (derLA_correct a r₁ w) (derLA_correct a r₂ w))
  | .intersection r₁ r₂ => exact (derLA_intersection a _ _ w).trans (and_congr (derLA_correct a r₁ w) (derLA_correct a r₂ w))
  | .complement r₁ r₂ => exact (derLA_complement a _ _ w).trans (and_congr (derLA_correct a r₁ w) (not_congr (derLA_correct a r₂ w)))
  | .mult r₁ r₂ =>
    refine (derLA_concat a (sem r₁).val (sem r₂).val w).trans ?_
    constructor
    . intro ⟨x, y, hx, hy, hc⟩; exact ⟨x, y, ((derLA_correct a r₁) x).mp hx, ((derLA_correct a r₂) y).mp hy, hc⟩
    . intro ⟨x, y, hx, hy, hc⟩; exact ⟨x, y, ((derLA_correct a r₁) x).mpr hx, ((derLA_correct a r₂) y).mpr hy, hc⟩
  | .star r b => exact (derLA_star a (sem r).val (sem b).val w).trans (star_congr (derLA_correct a r) (derLA_correct a b) w)
  | .lb r =>
    refine (kderLALaws.derLA_lb a (sem r) w).trans ?_
    match w with
    | .left _ [] _ | .right 0 _ _ => simp only [DLA, Expr.sem, lookbehind]; exact derLA_correct a r _
    | .left _ (_ :: _) _ | .middle _ _ _ | .right (_ + 1) _ _ => exact Iff.rfl
  | .la r =>
    refine (derLA_la a (sem r).val w).trans ?_
    match w with
    | .left lb [] la => exact der_correct a r (.left lb la [])
    | .right 0 lac [] => exact der_correct a r (.right lac 0 [])
    | .right 0 lac (z :: zs) => exact der_correct a r (.middle lac (z, zs) [])
    | .left _ (_ :: _) _ | .middle _ _ _ | .right (_ + 1) _ _ => simp [DLA, sem,  lookahead, Operators.lookahead]
  --| .lbStep r => exact derLA_correct a r w
  | .mStep r =>
    refine (kderLALaws.derLA_matchStep a (sem r) w).trans ?_
    match w with
    | .left _ _ _ => exact Iff.rfl
    | .middle 0 _ _ => exact Iff.rfl
    | .middle (m + 1) main la => exact derLA_correct a r (.middle m main la)
    | .right 0 _ _ => exact Iff.rfl
    | .right (m + 1) lac la => exact derLA_correct a r (.right m lac la)
  | .laStep r =>
    refine (kderLALaws.derLA_laStep a (sem r) w).trans ?_
    match w with
    | .left _ _ _ => exact Iff.rfl
    | .middle _ _ _ => exact Iff.rfl
    | .right _ 0 _ => exact Iff.rfl
    | .right mc (lac + 1) la => exact derLA_correct a r (.right mc lac la)
end


theorem der_congr {α} (a : α) {l₁ l₂ : kLang α n} (h : l₁ ≐ l₂) : der a l₁ ≐ der a l₂ := by
  intro v; simp only [der, Derivatives.der]; split <;> first | exact h _ | exact Iff.rfl

theorem derLB_congr {α} (a : α) {l₁ l₂ : kLang α n} (h : l₁ ≐ l₂) : derLB a l₁ ≐ derLB a l₂ := by
  intro v; simp only [derLB, Derivatives.derLB]; split <;> first | exact h _ | exact Iff.rfl

theorem derLA_congr {α} (a : α) {l₁ l₂ : kLang α n} (h : l₁ ≐ l₂) : derLA a l₁ ≐ derLA a l₂ := by
  intro v; simp only [derLA, Derivatives.derLA]; split <;> first | exact h _ | exact Iff.rfl

theorem der_word_congr {α} (tl : List α) {l₁ l₂ : kLang α n} (h : l₁ ≐ l₂) : der_word tl l₁ ≐ der_word tl l₂ := by
  induction tl generalizing n l₁ l₂ with
  | nil => exact h
  | cons y ys ih => exact ih (der_congr y h)

theorem derLB_word_congr {α} (tl : List α) {l₁ l₂ : kLang α n} (h : l₁ ≐ l₂) : derLB_word tl l₁ ≐ derLB_word tl l₂ := by
  induction tl generalizing n l₁ l₂ with
  | nil => exact h
  | cons y ys ih => exact ih (derLB_congr y h)

theorem derLA_word_congr {α} (tl : List α) {l₁ l₂ : kLang α n} (h : l₁ ≐ l₂) : derLA_word tl l₁ ≐ derLA_word tl l₂ := by
  induction tl generalizing n l₁ l₂ with
  | nil => exact h
  | cons y ys ih => exact ih (derLA_congr y h)

theorem der_word_correct {α} [DecidableEq α] (w : List α) (r : Expr α n):
    der_word w (sem r) ≐ sem (D_word w r) := by
  induction w generalizing r n with
  | nil => intro u; simp [der_word, D_word]
  | cons whd wtl ih =>
    intro u
    have e : (n + (whd :: wtl).length : Nat) = n.succ + wtl.length := by simp; omega
    exact (der_word_congr wtl (der_correct whd r) u).trans ((ih (D whd r) u).trans (sem_cast e (congrArg _ e) _ u).symm)

theorem derLB_word_correct {α} [DecidableEq α] (w : List α) (r : Expr α n) :
    derLB_word w (sem r) ≐ sem (DLB_word w r) := by
  induction w generalizing r n with
  | nil => intro u; simp [derLB_word, DLB_word]
  | cons whd wtl ih =>
    intro u
    have e : (n + (whd :: wtl).length : Nat) = n.succ + wtl.length := by simp; omega
    exact (derLB_word_congr wtl (derLB_correct whd r) u).trans ((ih (DLB whd r) u).trans (sem_cast e (congrArg _ e) _ u).symm)

theorem derLA_word_correct {α} [DecidableEq α] (w : List α) (r : Expr α n):
    derLA_word w (sem r) ≐ sem (DLA_word w r) := by
  induction w generalizing r n with
  | nil => intro u; simp [derLA_word, DLA_word]
  | cons whd wtl ih =>
    intro u
    have e : (n + (whd :: wtl).length : Nat) = n.succ + wtl.length := by simp; omega
    exact (derLA_word_congr wtl (derLA_correct whd r) u).trans ((ih (DLA whd r) u).trans (sem_cast e (congrArg _ e) _ u).symm)

/-- Theorem 4.2.3 — correctness of the existential derivative: `⟦xD_w r⟧ = xder_w ⟦r⟧`. -/
theorem xder_correct {α} [DecidableEq α] (s : List α) (r : Expr α n) :
    xder s (sem r) ≐ sem (xD s r):= by
  induction s generalizing r n with
  | nil => intro w; simp [xder, xD]
  | cons a tl ih =>
    intro w
    have : (derLB a (sem r) ∪ der a (sem r) ∪ derLA a (sem r)) ≐
        Expr.sem (.plus (.plus (DLB a r) (D a r)) (DLA a r)) := by
      intro u; simp [Expr.sem, kOperators.union, Operators.union, derLB_correct a r u, der_correct a r u, derLA_correct a r u, or_assoc]
    have h := (xder_congr tl _ _ this w).trans (ih (.plus (.plus (DLB a r) (D a r)) (DLA a r)) w)
    have e : (n + (a :: tl).length : Nat) = n.succ + tl.length := by simp; omega
    exact h.trans (sem_cast e (congrArg _ e) _ w).symm
