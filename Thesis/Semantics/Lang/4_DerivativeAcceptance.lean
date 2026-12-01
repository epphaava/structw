import Thesis.Semantics.Lang.«1_StructuredWords»
import Thesis.Semantics.Lang.«2_Operators»
import Thesis.Semantics.Lang.«3_Derivatives»
import Thesis.Semantics.Lang.Helpers.«4_DerivativeAcceptance»

namespace DerAccept

open StructuredWords
open DerAcceptHelpers
open Derivatives


-- (0, main, la) ∈ derLB w L ↔ (w, main, la) ∈ L
theorem derLB_word_iff {α} (L : Lang α) (x : α) (xs main la : List α) :
    derLB_word (x :: xs) L (mk_mcount_word 0 main la) ↔ L (.left (x, xs) main la) := by
  induction xs generalizing L x with
  | nil => cases main <;> exact Iff.rfl
  | cons x' xs' ih =>
    exact ih (derLB x L) x'

-- (mc + n, 0, la) ∈ der w L ↔ (mc, w, la) ∈ L
theorem der_word_iff {α} (L : Lang α) (mcount : Nat) (y : α) (ys la : List α) :
    der_word (y :: ys) L (.right (mcount + ys.length.succ) 0 la) ↔ L (.middle mcount (y, ys) la) := by
  induction ys generalizing L mcount y with
  | nil => cases mcount <;> simp [der_word, der]
  | cons y' ys' ih =>
    have := ih (der y L) (mcount + 1) y'
    have e : mcount + 1 + ys'.length.succ = mcount + (y' :: ys').length.succ := by simp [List.length_cons]; omega
    rw [e] at this
    exact this

-- (mc, lac + n, ε) ∈ derLA w L ↔ (mc, lac, w) ∈ L
theorem derLA_word_iff {α} (L : Lang α) (mcount lacount : Nat) (la : List α) :
    derLA_word la L (.right mcount (lacount + la.length) []) ↔ L (.right mcount lacount la) := by
  induction la generalizing L mcount lacount with
  | nil => simp [derLA_word]
  | cons z zs ih =>
    have := ih (derLA z L) (mcount) (lacount.succ)
    simp [Nat.add_assoc, Nat.one_add, derLA] at ⊢ this
    exact this
