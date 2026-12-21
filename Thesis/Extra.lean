import Thesis.Semantics.kLang.«1_StructuredWords»
import Thesis.Semantics.kLang.«2_Operators»
import Thesis.Semantics.kLang.«3_Derivatives»

-- Results not numbered in the thesis: extra laws and experiments.


open StructuredWords
open kStructuredWords
open kOperators

/- ==================== LA ============================ -/

-- ▷(K \ L) = ▷K \ ▷L
theorem la_complement_distribut (k l : kLang α n) : ▷ (k - l) ≐ (▷ k - ▷ l : kLang α n) := by
  intro w
  match w with
  | .left lb main la => cases main <;> simp [lookahead, complement, Operators.lookahead, Operators.complement]
  | .middle mc main la => simp [lookahead, complement, Operators.lookahead, Operators.complement]
  | .right mc lac la => cases mc <;> cases la <;> simp [lookahead, complement, Operators.lookahead, Operators.complement]

-- ▷K • ▷L = ▷(K ∩ L)
theorem la_concat_eq_la_inter (k l : kLang α n) : ▷ k • ▷ l ≐ ▷ (k ∩ l) := by
  intro w
  match w with
  | .left lb main la =>
    constructor
    · rintro ⟨w₁, w₂, hk, hl, ⟨pref, suff, rfl, rfl, rfl⟩⟩
      cases pref <;> cases suff <;> simp [lookahead, intersection, Operators.lookahead, Operators.intersection] at ⊢ hl hk
      exact ⟨hk, hl⟩
    · intro h
      cases main with
      | nil => exact ⟨.left lb [] la, .left lb [] la, h.1, h.2, [], [], rfl, rfl, by simp; rfl⟩
      | cons => simp [lookahead, Operators.lookahead] at h
  | .middle mc main la =>
    constructor
    · rintro ⟨w₁, w₂, hk, hl, ⟨pref, suff, hmain, rfl, rfl⟩ | ⟨mc₁, mc₂, rfl, rfl, rfl⟩⟩
      · cases pref <;> cases suff <;> simp [lookahead, Operators.lookahead] at hk
      · simp [lookahead, Operators.lookahead] at hl
    · simp [lookahead, Operators.lookahead]
  | .right mc lac la =>
    constructor
    · rintro ⟨w₁, w₂, hk, hl, ⟨mc₁, mc₂, rfl, rfl, rfl⟩⟩
      cases mc₁ <;> cases mc₂ <;> cases la <;> simp [intersection, lookahead, Operators.intersection, Operators.lookahead] at hk hl ⊢ <;> exact ⟨hk, hl⟩
    · intro h
      cases mc with
      | zero =>
        cases la with
        | nil => exact ⟨.right 0 lac [], .right 0 lac [], h.1, h.2, 0, 0, rfl, by simp, rfl⟩
        | cons hd tl => exact ⟨.right 0 lac (hd :: tl), .right 0 lac (hd :: tl), h.1, h.2, 0, 0, rfl, by simp, rfl⟩
      | succ => simp [lookahead, Operators.lookahead] at h


/- ==================== LB ============================ -/


-- ◁(K \ L) = ◁K \ ◁L
theorem lb_complement_distribut (k l : kLang α n) : ◁ (k - l) ≐ (◁ k - ◁ l : kLang α n) := by
  intro w
  match w with
  | .left lb main la => cases main <;> simp [lookbehind, complement, Operators.complement]
  | .middle mc main la => simp [lookbehind, complement, Operators.complement]
  | .right mc lac la => cases mc <;> cases la <;> simp [lookbehind, complement, Operators.complement]

-- ◁K • ◁L = ◁(K ∩ L)
theorem lb_concat_eq_lb_inter (k l : kLang α n) : ◁ k • ◁ l ≐ ◁ (k ∩ l) := by
  intro w
  match w with
  | .left lb main la =>
    constructor
    · rintro ⟨w₁, w₂, hk, hl, ⟨pref, suff, rfl, rfl, rfl⟩⟩
      cases pref <;> cases suff <;> simp [lookbehind, intersection, Operators.intersection] at ⊢ hl hk
      exact ⟨hk, hl⟩
    · intro h
      cases main with
      | nil => exact ⟨.left lb [] la, .left lb [] la, h.1, h.2, [], [], rfl, rfl, by simp; rfl⟩
      | cons => simp [lookbehind] at h
  | .middle mc main la =>
    constructor
    · rintro ⟨w₁, w₂, hk, hl, ⟨pref, suff, hmain, rfl, rfl⟩ | ⟨mc₁, mc₂, rfl, rfl, rfl⟩⟩
      · cases pref <;> cases suff <;> simp [lookbehind] at hk
      · simp [lookbehind] at hl
    · simp [lookbehind]
  | .right mc lac la =>
    constructor
    · rintro ⟨w₁, w₂, hk, hl, ⟨mc₁, mc₂, rfl, rfl, rfl⟩⟩
      cases mc₁ <;> cases mc₂ <;> cases la <;> simp [intersection, lookbehind, Operators.intersection] at hk hl ⊢ <;> exact ⟨hk, hl⟩
    · intro h
      cases mc with
      | zero =>
        cases la with
        | nil => exact ⟨.right 0 lac [], .right 0 lac [], h.1, h.2, 0, 0, rfl, by simp, rfl⟩
        | cons hd tl => exact ⟨.right 0 lac (hd :: tl), .right 0 lac (hd :: tl), h.1, h.2, 0, 0, rfl, by simp, rfl⟩
      | succ => simp [lookbehind] at h


/- standard lookarounds -/

def lbStd (l : kLang α n) : kLang α n := ⟨λ (w : Word α) =>
  match w with
  | .left lb [] la =>
      (∃ lbc, l (.middle lbc lb la)) ∨
      (∃ pref suff, lb.2 = pref ++ suff ∧ l (.left (lb.1, pref) suff la))
  | .right 0 lac la => ∃ lbc, l (.right lbc lac la)
  | _ => False
  , λ w h => by
  match w with
  | .left _ [] _ => simp [word_steps]
  | .right 0 lac la =>
    obtain ⟨lbc, h⟩ := h
    have := l.2 _ h
    simp [word_steps] at this ⊢; omega
  | .left _ (_ :: _) _ | .middle .. | .right (_ + 1) .. => simp at h⟩
prefix:max "◁ₛ" => lbStd


def laStd (l : kLang α n) : kLang α n := ⟨λ (w : Word α) =>
  match w with
  | .left lb [] la => ∃ pref suff, la = pref ++ suff ∧ l (.left lb pref suff)
  | .right 0 lac la =>
      (∃ k j, k + j = lac ∧ l (.right k j la)) ∨
      (∃ z pref suff, la = z :: pref ++ suff ∧ l (.middle lac (z, pref) suff))
  | _ => False
  , λ w h => by
  match w with
  | .left _ [] _ => simp [word_steps]
  | .right 0 lac la =>
    rcases h with ⟨k, j, rfl, h⟩ | ⟨z, pref, suff, _, h⟩
    · have := l.2 _ h; simp [word_steps] at this ⊢; omega
    · have := l.2 _ h; simp [word_steps] at this ⊢; omega
  | .left _ (_ :: _) _ | .middle .. | .right (_ + 1) .. => simp at h⟩
prefix:max "▷ₛ" => laStd
