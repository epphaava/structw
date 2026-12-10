import Thesis.Semantics.Lang.«1_StructuredWords»
import Thesis.Semantics.Lang.«2_Operators»
import Thesis.Semantics.Lang.«3_Derivatives»
import Thesis.Semantics.Lang.Helpers.«6_LookaheadDerivativeLaws»

namespace derLALaws

open StructuredWords
open Operators
open Derivatives
open derLALawsHelpers

-- Proposition 3.4.1 (Derivative laws for structured languages).

theorem derLA_empty (a : α) : derLA a ∅ ≐ ∅ := by
  intro w
  match w with
  | .left _ _ _ => simp [derLA, empty]
  | .middle _ _ _ => simp [derLA, empty]
  | .right mcount lacount _ => cases mcount <;> cases lacount <;> simp [derLA, empty]

theorem derLA_unit (a : α) : derLA a I ≐ ⇑ 0 1 I := by
  intro w
  match w with
  | .left _ _ _ => simp [shift, derLA]
  | .middle _ _ _ => simp [shift, derLA]
  | .right mcount lacount _ => cases mcount <;> cases lacount <;> simp [shift, derLA, unit]

theorem derLA_top (a : α) : derLA a T ≐ ⇑ 0 1 T := by
  intro w
  match w with
  | .left _ _ _ => simp [derLA, shift]
  | .middle _ _ _ => simp [derLA, shift]
  | .right mcount lacount _ => cases mcount <;> cases lacount <;> simp [derLA, shift, top]

theorem derLA_symb (a b : α) : derLA b (#a) ≐ ∅ := by
  intro w
  match w with
  | .left _ _ _ => simp [derLA, empty]
  | .middle _ _ _ => simp [derLA, empty]
  | .right mcount lacount _ => cases mcount <;> cases lacount <;> simp [derLA, empty, symb]

theorem derLA_union (a : α) (k l : Lang α) : derLA a (k ∪ l) ≐ derLA a k ∪ derLA a l := by
  intro w
  match w with
  | .left _ _ _ => simp [derLA, union]
  | .middle _ _ _ => simp [derLA, union]
  | .right mcount lacount _ => cases mcount <;> cases lacount <;> simp [derLA, union]

theorem derLA_intersection (a : α) (k l : Lang α): derLA a (k ∩ l) ≐ (derLA a k) ∩ (derLA a l) := by
  intro w
  match w with
  | .left _ _ _ => simp [derLA, intersection]
  | .middle _ _ _ => simp [derLA, intersection]
  | .right mcount lacount _ => cases mcount <;> cases lacount <;> simp [derLA, intersection]

theorem derLA_complement (a : α) (k l : Lang α): derLA a (k - l) ≐ ((derLA a k) - (derLA a l)) := by
  intro w
  match w with
  | .left _ _ _ => simp [derLA, complement]
  | .middle _ _ _ => simp [derLA, complement]
  | .right mcount lacount _ => cases mcount <;> cases lacount <;> simp [derLA, complement]

theorem derLA_concat (a : α) (k l : Lang α) : derLA a (k • l) ≐ derLA a k • derLA a l := by
  intro w
  match w with
  | .left _ _ _ =>
    constructor
    . simp [derLA]
    . rintro ⟨_, _, hk, _, _, _, _, rfl, _⟩; simp [derLA] at hk
  | .middle _ _ _ =>
    constructor
    . simp [derLA]
    . rintro ⟨_, _, hk, hl, ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl⟩⟩
      · simp [derLA] at hk
      · simp [derLA] at hl
  | .right mcount lacount la =>
    constructor
    . cases lacount with
      | zero => simp [derLA]
      | succ lacount => rintro ⟨_, _, hk, hl, mc₁, mc₂, hmcount, rfl, rfl⟩; exact ⟨.right mc₁ (mc₂ + lacount).succ la, .right mc₂ lacount.succ la, hk, hl, mc₁, mc₂, hmcount, rfl, rfl⟩
    . rintro ⟨_, _, hk, hl, mc₁, mc₂, rfl, rfl, rfl⟩;
      cases lacount with
      | zero => simp [derLA] at hl
      | succ lacount => exact ⟨.right mc₁ (mc₂ + lacount) (a :: la), .right mc₂ lacount (a :: la), hk, hl, mc₁, mc₂, rfl, rfl, rfl⟩


theorem derLA_star (a : α) (l base : Lang α) : derLA a (star l base) ≐ star (derLA a l) (derLA a base) := by
  intro w
  match w with
  | .left _ _ _ =>
    simp [derLA]; intro h
    cases h with
    | inUnit _ hu => simp [derLA] at hu
    | inConcat w₁ _ _ hl _ hwc => obtain ⟨_, _, _, rfl, _⟩ := hwc; simp [derLA] at hl
  | .middle mcount main la =>
    simp [derLA]
    suffices key : ∀ w, star_help (derLA a l) (derLA a base) w →
        ∀ mcount main la, w = .middle mcount main la → False from
      fun h => key _ h mcount main la rfl
    intro _ h
    induction h with
    | inUnit _ hu => intro _ _ _ hw; subst hw; simp [derLA] at hu
    | inConcat w₁ w₂ _ hl _ hwc ih =>
      intro _ _ _ rfl;
      rcases hwc with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl⟩
      · simp [derLA] at hl
      · exact ih _ _ _ rfl
  | .right mcount lacount la =>
    cases lacount with
    | zero =>
      simp [derLA]
      suffices key : ∀ w, star_help (derLA a l) (derLA a base) w →
          ∀ mcount la, w = .right mcount 0 la → False from
        fun h => key _ h mcount la rfl
      intro _ h
      induction h with
      | inUnit _ hu => intro _ _ hw; subst hw; simp [derLA] at hu
      | inConcat w₁ w₂ _ hl _ hwc ih => intro _ _ rfl; obtain ⟨_, _, _, _, rfl⟩ := hwc; exact ih _ _ rfl
    | succ lacount => exact derLA_star_right a l base mcount lacount la


theorem derLA_lb (a : α) (l : Lang α) : derLA a (◁ l) ≐ (◁ (derLA a l)) := by
  intro w
  match w with
  | .left _ main _ => cases main <;> simp [lookbehind, derLA]
  | .middle _ _ _ => simp [lookbehind, derLA]
  | .right mcount lacount _ => cases mcount <;> cases lacount <;> simp [derLA, lookbehind]

theorem derLA_la (a : α) (l : Lang α) : derLA a (▷ l) ≐ ▷ (der a l)  := by
  intro w
  match w with
  | .left _ main _ => cases main <;> simp [derLA, lookahead, der]
  | .middle _ _ _ => simp [derLA, lookahead]
  | .right mcount lacount la => cases mcount <;> cases lacount <;> cases la <;> simp [derLA, lookahead, der, toList]

theorem derLA_step (a : α) (mc lac : Nat) (l : Lang α) : derLA a (↑ mc lac l) ≐ ⇑ 0 1 (↑ mc lac.succ (derLA a l)) := by
  intro w
  match w with
  | .left _ _ _ => simp [derLA, shift]
  | .middle _ _ _ => simp [derLA, shift]
  | .right mcount lacount _ =>
    cases lacount with
    | zero => simp [derLA, shift]
    | succ k =>
      by_cases h : k ≤ lac
      · have e : ((lac + 1 - k : Nat) = (lac - k) + 1) := by omega
        simp [derLA, shift, step, e, h]; omega
      · have e : ((lac + 1 - k : Nat) = 0) := by omega
        simp [derLA, shift, step, e, h]

theorem derLA_shift (a : α) (mc lac : Nat) (l : Lang α) : derLA a (⇑ mc lac l) ≐ ⇑ mc lac (derLA a l) := by
  intro w
  match w with
  | .left _ _ _ => simp [derLA, shift]
  | .middle _ _ _ => simp [derLA, shift]
  | .right mcount lacount _ =>
    cases lacount with
    | zero => simp [derLA, shift]
    | succ k =>
      by_cases h : lac ≤ k
      · simp [derLA, shift, h, Nat.succ_sub h]; omega
      · have : ((k + 1 - lac : Nat) = 0) := by omega
        simp [derLA, shift, this]; omega

end derLALaws
