import Thesis.Semantics.kLang.«1_StructuredWords»
import Thesis.Semantics.Lang.«2_Operators»

namespace kOperators

open StructuredWords
open kStructuredWords
open Operators

theorem wc_steps {u v w : Word α} (h : wc u v w) : w.word_steps ≤ u.word_steps := by
  cases w with
  | left => simp [word_steps]
  | middle _ _ _ => rcases h with ⟨_, _, _, rfl, rfl⟩ | ⟨mc₁, mc₂, hmc, rfl, rfl⟩ <;> simp [word_steps]; omega
  | right mc lac la =>
    obtain ⟨mc₁, mc₂, hmc, rfl, rfl⟩ := h
    simp [word_steps]; omega

-- Definition 3.3.2 (Language operators), restricted to kLang.

def empty : kLang α n := ⟨∅, λ _ h => h.elim⟩
notation "∅" => empty

def unit : kLang α n := ⟨λ w => w.word_steps ≤ n ∧ I w, λ _ h => h.1⟩
notation "I" => unit

def unit₁ : kLang α n := ⟨λ w => w.word_steps ≤ n ∧ Operators.unit₁ w, λ _ h => h.1⟩
notation "I₁" => unit₁

def unit₂ : kLang α n := ⟨λ w => w.word_steps ≤ n ∧ Operators.unit₂ w, λ _ h => h.1⟩
notation "I₂" => unit₂

def symb {α} (a : α) : kLang α n := ⟨#a, λ w h => by
  match w with
  | .left .. => simp [word_steps]
  | .middle 0 .. => simp [word_steps]
  | .middle (_ + 1) .. | .right .. => simp [Operators.symb] at h⟩
prefix:max "#" => symb

def union (k l : kLang α n) : kLang α n := ⟨k.1 ∪ l.1, λ w h => h.elim (k.2 w) (l.2 w)⟩
infixr:55 " ∪ " => union

def intersection (k l : kLang α n) : kLang α n := ⟨k.1 ∩ l.1, λ w h => k.2 w h.1⟩
infixl:55 " ∩ " => intersection

def complement (k l : kLang α n) : kLang α n := ⟨k.1 - l.1, λ w h => k.2 w h.1⟩
infixl:30 " - " => complement

def concat {α} (k l : kLang α n) : kLang α n := ⟨k.1 • l.1, λ w h => by
  obtain ⟨u, v, hu, _, hwc⟩ := h
  exact Nat.le_trans (wc_steps hwc) (k.2 u hu)⟩
infixr:60 " • " => concat

def star (l base : kLang α n) : kLang α n := ⟨Operators.star l.1 base.1, λ w h => by
  cases h with
  | inUnit _ hb => exact base.2 w hb
  | inConcat u v _ hu _ hwc => exact Nat.le_trans (wc_steps hwc) (l.2 u hu)⟩

def lookbehind (l : kLang α n) : kLang α n := ⟨
  λ w =>
  match w with
  | .left lb [] la => l (.middle n lb la)
  | .right 0 mc la => l (.right (n-mc) mc la)
  | _ => False
  , λ w h => by
  match w with
  | .left _ [] _ => simp [word_steps]
  | .right 0 lac la =>
    have := l.2 _ h
    simp [word_steps] at this ⊢; omega
  | .left _ (_ :: _) _ | .middle .. | .right (_ + 1) .. => simp at h⟩
prefix:max "◁" => lookbehind

def lookahead (l : kLang α n) : kLang α n := ⟨▷ l.1, λ w h => by
  match w with
  | .left _ [] _ => simp [word_steps]
  | .right 0 lac [] => have := l.2 _ h; simp [word_steps] at ⊢ this; exact this
  | .right 0 lac (_ :: _) => have := l.2 _ h; simp [word_steps] at ⊢ this; exact this⟩
prefix:max "▷" => lookahead

def lbStep (l : kLang α n) : kLang α (n.succ) := ⟨↑₁ l.1, λ w h => Nat.le_succ_of_le (l.2 w h)⟩
prefix:max "↑₁" => lbStep

def matchStep (l : kLang α n) : kLang α (n.succ) := ⟨↑₂ l.1, λ w h => by
  match w with
  | .middle (_ + 1) .. => have hb := l.2 _ h; simp [word_steps] at hb ⊢; omega
  | .right (_ + 1) .. => have hb := l.2 _ h; simp [word_steps] at hb ⊢; omega⟩
prefix:max "↑₂" => matchStep

def laStep (l : kLang α n) : kLang α (n.succ) := ⟨↑₃ l.1, λ w h => by
  match w with
  | .right _ (_ + 1) _ => have hb := l.2 _ h; simp [word_steps] at hb ⊢; omega⟩
prefix:max "↑₃" => laStep


def top : kLang α n := ⟨λ w => w.word_steps ≤ n, λ _ h => h⟩
notation "T" => top

def unit₃ : (n : Nat) → kLang α n
  | 0 => ∅
  | m + 1 => ↑₂ (I : kLang α m)
notation "I₃" => unit₃


theorem kfoldr_symb {alph : List α} {B : kLang α n} {a : α} {w : Word α}
    (ha : a ∈ alph) (h : Operators.symb a w) : (alph.foldr (λ a (acc : kLang α n) => #a ∪ acc) B).1 w := by
  induction alph with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | h'
    · exact Or.inl h
    · exact Or.inr (ih h')

theorem kfoldr_base {alph : List α} {B : kLang α n} {w : Word α}
    (h : B.1 w) : (alph.foldr (λ a (acc : kLang α n) => #a ∪ acc) B).1 w := by
  induction alph with
  | nil => exact h
  | cons _ _ ih => exact Or.inr ih

theorem top_star (n : Nat) (alph : List α) (halph : ∀ a, a ∈ alph) :
    (star (alph.foldr (λ a acc => #a ∪ acc) ⟨λ w => w.word_steps ≤ n ∧ ↑₂ (I : Lang α) w, λ _ h => h.1⟩) I : kLang α n) ≐ (T : kLang α n) := by
  intro w
  refine ⟨λ h => Subtype.property (star _ _ : kLang α n) w h, λ hn => ?_⟩
  have hs : ∀ a v, Operators.symb a v → _ := λ a _ h => kfoldr_symb (B := ⟨λ w => w.word_steps ≤ n ∧ ↑₂ (I : Lang α) w, λ _ h => h.1⟩) (halph a) h
  have hm : ∀ v, word_steps v ≤ n → Operators.matchStep Operators.unit v → _ :=
    λ _ hv h => kfoldr_base (alph := alph) (B := ⟨λ w => w.word_steps ≤ n ∧ ↑₂ (I : Lang α) w, λ _ h => h.1⟩) ⟨hv, h⟩
  have hb : ∀ v, word_steps v ≤ n → Operators.unit v → (I : kLang α n).1 v := λ _ hv h => ⟨hv, h⟩
  cases w with
  | left lb main la => exact Operators.star_left n _ _ hs hb main lb la
  | middle mc main la => exact Operators.star_middle n _ _ hs hm hb mc main la hn
  | right mc lac la => exact Operators.star_right n _ _ hm hb mc lac la hn

end kOperators
