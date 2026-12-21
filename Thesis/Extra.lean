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


-- 1 \ ▷ l = ▷ (T \ l)
theorem neg_lookahead (l : kLang α n) : (I - ▷ l : kLang α n) ≐ ▷ (T - l) := by
  intro w
  match w with
  | .left lb main la => cases main <;> simp [lookahead, Operators.lookahead, top, complement, Operators.complement, unit, Operators.unit, Operators.union, Operators.unit₁, Operators.unit₂, word_steps]
  | .middle mc main la => simp [lookahead, Operators.lookahead, top, complement, Operators.complement, unit, Operators.unit, Operators.union, Operators.unit₁, Operators.unit₂, word_steps]
  | .right mc lac la => cases mc <;> cases la <;> cases lac <;> simp [lookahead, Operators.lookahead, top, complement, Operators.complement, unit, Operators.unit, Operators.union, Operators.unit₁, Operators.unit₂, word_steps]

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

-- 1 \ ◁ l = ◁ (T \ l)
theorem neg_lookbehind (l : kLang α n) : (I - ◁ l : kLang α n) ≐ ◁ (T - l) := by
  intro w
  match w with
  | .left lb main la => cases main <;> simp [lookbehind, top, complement, Operators.complement, unit, Operators.unit, Operators.union, Operators.unit₁, Operators.unit₂, word_steps]
  | .middle mc main la => simp [lookbehind,  top, complement, Operators.complement, unit, Operators.unit, Operators.union, Operators.unit₁, Operators.unit₂, word_steps]
  | .right mc lac la => cases mc <;> cases la <;> cases lac <;> simp [lookbehind, top, complement, Operators.complement, unit, Operators.unit, Operators.union, Operators.unit₁, Operators.unit₂, word_steps] <;> intro _ <;> omega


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


theorem lbTolbStd (l : kLang α n) : ◁ (T • l) ≐ ◁ₛ l := by
  intro w
  match w with
  | .left lb main la =>
    cases main with
    | nil =>
      simp [lookbehind, lbStd, concat, Operators.concat, top]
      constructor
      · rintro ⟨x, _, y, hy, ⟨pref, suff, h, rfl, rfl⟩ | ⟨m₁, m₂, _, rfl, rfl⟩⟩
        · exact Or.inr ⟨pref, suff, h, hy⟩
        · exact Or.inl ⟨m₂, hy⟩
      · rintro (⟨lbc, h⟩ | ⟨pref, suff, hs, h⟩)
        · have hb := l.2 _ h
          simp [word_steps] at hb
          exact ⟨.right (n - lbc) lbc (toList lb ++ la), by simp [word_steps]; omega, _, h, Or.inr ⟨n - lbc, lbc, by omega, rfl, rfl⟩⟩
        · exact ⟨.middle n (lb.1, pref) (suff ++ la), by simp [word_steps], _, h, Or.inl ⟨pref, suff, hs, rfl, rfl⟩⟩
    | cons y ys => simp [lookbehind, lbStd]
  | .middle mc main la => simp [lookbehind, lbStd]
  | .right mc lac la =>
    cases mc with
    | zero =>
      simp [lookbehind, lbStd, concat, Operators.concat, top]
      constructor
      · rintro ⟨x, _, y, hy, m₁, m₂, _, rfl, rfl⟩
        exact ⟨m₂, hy⟩
      · intro ⟨lbc, h⟩
        have hb := l.2 _ h
        simp [word_steps] at hb
        exact ⟨.right (n - (lac + lbc)) (lbc + lac) la, by simp [word_steps]; omega, _, h, n - (lac + lbc), lbc, by omega, rfl, rfl⟩
    | succ mc => simp [lookbehind, lbStd]

theorem laTolaStd (l : kLang α n) : ▷ (l • T) ≐ ▷ₛ l := by
  intro w
  match w with
  | .left lb main la =>
    cases main with
    | nil =>
      simp [lookahead, Operators.lookahead, laStd, concat, Operators.concat, top]
      constructor
      · rintro ⟨x, hx, y, _, pref, suff, h, rfl, rfl⟩
        exact ⟨pref, suff, h, by simp at hx; exact hx⟩
      · intro ⟨pref, suff, h, hx⟩
        exact ⟨_, hx, _, by simp [word_steps], pref, suff, h, by simp, rfl⟩
    | cons y ys => simp [lookahead, Operators.lookahead, laStd]
  | .middle mc main la => simp [lookahead, Operators.lookahead, laStd]
  | .right mc lac la =>
    cases mc with
    | zero =>
      cases la with
      | nil =>
        simp [lookahead, Operators.lookahead, laStd, concat, Operators.concat, top, Operators.wc]
        constructor
        · rintro ⟨x, hx, y, _, m₁, m₂, rfl, rfl, rfl⟩
          exact ⟨m₁, m₂, rfl, hx⟩
        · rintro ⟨k, j, rfl, hx⟩
          have hb := l.2 _ hx
          simp [word_steps] at hb
          exact ⟨_, hx, _, by simp [word_steps]; omega, k, j, rfl, rfl, rfl⟩
      | cons z zs =>
        simp [lookahead, Operators.lookahead, laStd, concat, Operators.concat, top]
        constructor
        · rintro ⟨x, hx, y, _, ⟨pref, suff, h, rfl, rfl⟩ | ⟨m₁, m₂, rfl, rfl, rfl⟩⟩
          · exact Or.inr ⟨z, pref, suff, ⟨rfl, h⟩, by simp at hx; exact hx⟩
          · exact Or.inl ⟨m₁, m₂, rfl, by simp at hx; exact hx⟩
        · rintro (⟨k, j, rfl, hx⟩ | ⟨_, pref, suff, ⟨rfl, h⟩, hx⟩)
          · have hb := l.2 _ hx
            simp [word_steps] at hb
            exact ⟨_, hx, _, by simp [word_steps]; omega, Or.inr ⟨k, j, rfl, by simp [toList], rfl⟩⟩
          · exact ⟨_, hx, _, by simp [word_steps], Or.inl ⟨pref, suff, h, by simp, rfl⟩⟩
    | succ mc => simp [lookahead, Operators.lookahead, laStd]
