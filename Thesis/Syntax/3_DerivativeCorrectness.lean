import Thesis.Syntax.«1_Expressions»
import Thesis.Syntax.«2_Derivatives»
import Thesis.Syntax.Helpers.«3_DerivativeCorrectness»
import Thesis.Semantics.kLang.«3_Derivatives»
import Thesis.Semantics.kLang.«5_LookbehindDerivativeLaws»
import Thesis.Semantics.kLang.«6_LookaheadDerivativeLaws»
import Thesis.Semantics.kLang.«7_DerivativeLaws»

namespace DerCorrect

open SRegex
open SRegexDerivatives

open derLaws
open derLBLaws
open derLALaws
open StructuredWords
open kStructuredWords
open kOperators
open DerCorrectHelpers
open kDerivatives
open Steps

mutual

theorem der_correct {α} [DecidableEq α] (a : α) (r : SRegex α n) : der a (sem r) ≐ sem (D a r) := by
  intro w
  match r with
  | .empty => exact der_empty a w
  | .unit ss hs => rcases w with ⟨⟩ | ⟨_ | _, _, _⟩ | ⟨_ | _, _ | _, _⟩ <;> simp [D, sem, der, Derivatives.der, atom_iff, sem.steps, kOperators.unit, Operators.unit, kOperators.empty, Operators.empty,  word_steps]
  | .top ss hs =>
    simp [D, sem, Steps.mStep, atom_map_iff]
    rcases w with ⟨⟩ | ⟨_ | mc, main, la⟩ | ⟨_ | mc, _ | lac, la⟩ <;> simp [der, Derivatives.der, atom_iff, sem.steps,  mStepSingle, word_steps]
    . exact ⟨λ ⟨s, hla, hm, hs, _⟩ => ⟨s, hla, hm, ⟨hs, hla⟩, by simp [top, word_steps]⟩, λ ⟨s, hla, hm, ⟨hs, _⟩, _⟩ => ⟨s, hla, hm, hs, by simp [top, word_steps]⟩⟩
    . exact ⟨λ ⟨s, hla, hm, hs, _⟩ => ⟨s, hm, by omega, ⟨hs, hla⟩, by simp [top, word_steps]⟩, λ ⟨s, hm, hla, ⟨hs, _⟩, _⟩ => ⟨s, hla, by omega, hs, by simp [top, word_steps]⟩⟩
    . intros; omega
  | .symbol b ss hs =>
    by_cases h : a = b
    · subst h
      simp [D, sem, Steps.mStep, atom_map_iff]
      rcases w with ⟨⟩ | ⟨_ | mc, main, la⟩ | ⟨_ | mc, _ | lac, la⟩ <;> simp [der, Derivatives.der, atom_iff, sem.steps, mStepSingle, kOperators.unit, Operators.unit, kOperators.symb, Operators.symb, toList, word_steps]
      . exact ⟨fun ⟨s, h₁, h₂, h₃⟩ => ⟨s, h₃, h₂, h₁⟩, fun ⟨s, h₁, h₂, h₃⟩ => ⟨s, h₃, h₂, h₁⟩⟩
      . intros; omega
    · rcases w with ⟨⟩ | ⟨_ | mc, main, la⟩ | ⟨_ | mc, _ | lac, la⟩ <;> simp [D, h, sem, der, Derivatives.der, atom_iff, sem.steps, empty, Operators.empty, kOperators.symb, Operators.symb, toList, Ne.symm h, word_steps]
  | .plus r₁ r₂ => exact (der_union a _ _ w).trans (or_congr (der_correct a r₁ w) (der_correct a r₂ w))
  | .intersection r₁ r₂ => exact (der_intersection a _ _ w).trans (and_congr (der_correct a r₁ w) (der_correct a r₂ w))
  | .complement r₁ r₂ => exact (der_complement a _ _ w).trans (and_congr (der_correct a r₁ w) (not_congr (der_correct a r₂ w)))
  | .mult r₁ r₂ =>
    refine (der_concat a (sem r₁).val (sem r₂).val w).trans ?_
    constructor
    · rintro (⟨x, y, hx, hy, hc⟩ | ⟨x, y, hx, hy, hc⟩)
      · exact Or.inl ⟨x, y, (der_correct a r₁ x).mp hx, (derLB_correct a r₂ y).mp hy, hc⟩
      · exact Or.inr ⟨x, y, (derLA_correct a r₁ x).mp hx, (der_correct a r₂ y).mp hy, hc⟩
    · rintro (⟨x, y, hx, hy, hc⟩ | ⟨x, y, hx, hy, hc⟩)
      · exact Or.inl ⟨x, y, (der_correct a r₁ x).mpr hx, (derLB_correct a r₂ y).mpr hy, hc⟩
      · exact Or.inr ⟨x, y, (derLA_correct a r₁ x).mpr hx, (der_correct a r₂ y).mpr hy, hc⟩
  | .star r b =>
    refine (der_star_base a (sem r).val (sem b).val w).trans ?_
    have hb : (der a (sem b) ∪ (der a (sem r) • star (derLB a (sem r)) (derLB a (sem b)))) ≐
        (sem (D a b) ∪ (sem (D a r) • star (sem (DLB a r)) (sem (DLB a b)))) :=
      λ y => or_congr (der_correct a b y)
        (concat_congr (der_correct a r) (star_congr (derLB_correct a r) (derLB_correct a b)) y)
    exact star_congr (derLA_correct a r) hb w
  | .lb r => exact der_lb a (sem r).val w
  | .la r => exact der_la a (sem r).val w

theorem derLB_correct {α} [DecidableEq α] (a : α) (r : SRegex α n): derLB a (sem r) ≐ sem (DLB a r) := by
  intro w
  match r with
  | .empty => exact derLB_empty a w
  | .unit ss h =>
    match w with
    | .left lb main la =>
      simp [DLB, sem, derLB, Derivatives.derLB, atom_iff, lbStep, sem.steps, unit, Operators.unit, toList, word_steps]
      constructor <;> intro ⟨s, hs⟩ <;> exact ⟨s, by simp [hs]⟩
    | .middle mc main la =>
      cases mc <;> simp [DLB, sem, derLB, Derivatives.derLB, atom_iff, lbStep, sem.steps, unit, Operators.unit, toList, word_steps]
    | .right mc lac la =>
      cases mc <;> cases lac <;> simp [DLB, sem, derLB, Derivatives.derLB, atom_iff, lbStep, sem.steps, unit, Operators.unit, toList, word_steps]
      · constructor <;> intro ⟨s, hs⟩ <;> exact ⟨s, by simp [hs]⟩
      · intros; omega
      · intros; omega
      · intros; omega
  | .top ss h =>
    match w with
    | .left lb main la =>
      simp [DLB, sem, derLB, Derivatives.derLB, atom_iff, lbStep, sem.steps, kOperators.top, toList, word_steps]
      constructor <;> intro ⟨s, hs⟩ <;> exact ⟨s, by simp_all⟩
    | .middle mc main la =>
      cases mc <;> simp [DLB, sem, derLB, Derivatives.derLB, atom_iff, lbStep, sem.steps, kOperators.top, toList, word_steps]
      · constructor <;> intro ⟨s, hs⟩ <;> exact ⟨s, by simp_all⟩
      · intros; omega
    | .right mc lac la =>
      cases mc <;> cases lac <;> simp [DLB, sem, derLB, Derivatives.derLB, atom_iff, lbStep, sem.steps, kOperators.top, toList, word_steps]
      · constructor <;> intro ⟨s, hs⟩ <;> exact ⟨s, by simp_all⟩
      · intros; omega
      · intros; omega
      · intros; omega
  | .symbol b ss h =>
    match w with
    | .left lb main la =>
      simp [DLB, sem, derLB, Derivatives.derLB, atom_iff, lbStep, sem.steps, kOperators.symb, Operators.symb, toList, word_steps]
      constructor <;> intro ⟨s, hs⟩ <;> exact ⟨s, by simp_all⟩
    | .middle mc (y, l) la =>
      cases mc <;> cases l <;> simp [DLB, sem, derLB, Derivatives.derLB, atom_iff, lbStep, sem.steps, kOperators.symb, Operators.symb, toList, word_steps]
      · constructor <;> intro ⟨s, hs⟩ <;> exact ⟨s, by simp_all⟩
      · intros; omega
    | .right mc lac la =>
      cases mc <;> cases lac <;> simp [DLB, sem, derLB, Derivatives.derLB, atom_iff, lbStep, sem.steps, kOperators.symb, Operators.symb, toList, word_steps]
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
    | .left _ [] _ | .right 0 _ _ => simp only [DLB, SRegex.sem, lookbehind]; exact der_correct a r _
    | .left _ (_ :: _) _ | .middle _ _ _ | .right (_ + 1) _ _ => exact Iff.rfl
  | .la r =>
    refine (derLB_la a (sem r).val w).trans ?_
    match w with
    | .left lb [] la => exact derLB_correct a r (.left lb la [])
    | .right 0 lac [] => exact derLB_correct a r (.right lac 0 [])
    | .right 0 lac (z :: zs) => exact derLB_correct a r (.middle lac (z, zs) [])
    | .left _ (_ :: _) _ | .middle _ _ _ | .right (_ + 1) _ _ => simp [SRegex.sem, DLB, lookahead, Operators.lookahead]

theorem derLA_correct {α} [DecidableEq α] (a : α) (r : SRegex α n) : derLA a (sem r) ≐ sem (DLA a r) := by
  intro w
  match r with
  | .empty => exact derLA_empty a w
  | .unit ss hs =>
    simp [DLA, sem, Steps.laStep, atom_map_iff]
    rcases w with ⟨⟩ | ⟨⟩ | ⟨mc, _ | lac, la⟩ <;> simp [derLA, Derivatives.derLA, atom_iff, sem.steps, laStepSingle,  word_steps]
    exact ⟨λ ⟨s, hm, hla, hs, h⟩ => ⟨s, hm, hla, hs, h⟩, λ ⟨s, hm, hla, hs, h⟩ => ⟨s, hm, hla, hs, h⟩⟩
  | .top ss hs =>
    simp [DLA, sem, Steps.laStep, atom_map_iff]
    rcases w with ⟨⟩ | ⟨⟩ | ⟨mc, _ | lac, la⟩ <;> simp [derLA, Derivatives.derLA, atom_iff, sem.steps, laStepSingle, top, word_steps]
  | .symbol b ss hs => rcases w with ⟨⟩ | ⟨⟩ | ⟨mc, _ | lac, la⟩ <;> simp [DLA, sem, derLA, Derivatives.derLA, atom_iff, sem.steps, empty, Operators.empty, kOperators.symb, Operators.symb, word_steps]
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
    | .left _ [] _ | .right 0 _ _ => simp only [DLA, SRegex.sem, lookbehind]; exact derLA_correct a r _
    | .left _ (_ :: _) _ | .middle _ _ _ | .right (_ + 1) _ _ => exact Iff.rfl
  | .la r =>
    refine (derLA_la a (sem r).val w).trans ?_
    match w with
    | .left lb [] la => exact der_correct a r (.left lb la [])
    | .right 0 lac [] => exact der_correct a r (.right lac 0 [])
    | .right 0 lac (z :: zs) => exact der_correct a r (.middle lac (z, zs) [])
    | .left _ (_ :: _) _ | .middle _ _ _ | .right (_ + 1) _ _ => simp [DLA, sem,  lookahead, Operators.lookahead]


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

theorem der_word_correct {α} [DecidableEq α] (w : List α) (r : SRegex α n):
    der_word w (sem r) ≐ sem (D_word w r) := by
  induction w generalizing r n with
  | nil => intro u; simp [der_word, D_word]
  | cons whd wtl ih =>
    intro u
    have e : (n + (whd :: wtl).length : Nat) = n.succ + wtl.length := by simp; omega
    exact (der_word_congr wtl (der_correct whd r) u).trans ((ih (D whd r) u).trans (sem_cast e (congrArg _ e) _ u).symm)

theorem derLB_word_correct {α} [DecidableEq α] (w : List α) (r : SRegex α n) :
    derLB_word w (sem r) ≐ sem (DLB_word w r) := by
  induction w generalizing r n with
  | nil => intro u; simp [derLB_word, DLB_word]
  | cons whd wtl ih =>
    intro u
    have e : (n + (whd :: wtl).length : Nat) = n.succ + wtl.length := by simp; omega
    exact (derLB_word_congr wtl (derLB_correct whd r) u).trans ((ih (DLB whd r) u).trans (sem_cast e (congrArg _ e) _ u).symm)

theorem derLA_word_correct {α} [DecidableEq α] (w : List α) (r : SRegex α n):
    derLA_word w (sem r) ≐ sem (DLA_word w r) := by
  induction w generalizing r n with
  | nil => intro u; simp [derLA_word, DLA_word]
  | cons whd wtl ih =>
    intro u
    have e : (n + (whd :: wtl).length : Nat) = n.succ + wtl.length := by simp; omega
    exact (derLA_word_congr wtl (derLA_correct whd r) u).trans ((ih (DLA whd r) u).trans (sem_cast e (congrArg _ e) _ u).symm)

/-- Theorem 4.2.3 — correctness of the existential derivative: `⟦xD_w r⟧ = xder_w ⟦r⟧`. -/
theorem xder_correct {α} [DecidableEq α] (s : List α) (r : SRegex α n) :
    xder s (sem r) ≐ sem (xD s r):= by
  induction s generalizing r n with
  | nil => intro w; simp [xder, xD]
  | cons a tl ih =>
    intro w
    have : (derLB a (sem r) ∪ der a (sem r) ∪ derLA a (sem r)) ≐
        SRegex.sem (.plus (.plus (DLB a r) (D a r)) (DLA a r)) := by
      intro u; simp [SRegex.sem, kOperators.union, Operators.union, derLB_correct a r u, der_correct a r u, derLA_correct a r u, or_assoc]
    have h := (xder_congr tl _ _ this w).trans (ih (.plus (.plus (DLB a r) (D a r)) (DLA a r)) w)
    have e : (n + (a :: tl).length : Nat) = n.succ + tl.length := by simp; omega
    exact h.trans (sem_cast e (congrArg _ e) _ w).symm
