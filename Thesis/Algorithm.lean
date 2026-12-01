import Thesis.Syntax.«1_Expressions»
import Thesis.Syntax.«2_Derivatives»
import Thesis.Syntax.Helpers.«3_DerivativeCorrectness»
import Thesis.Syntax.«4_Nullability»
import Thesis.Syntax.«3_DerivativeCorrectness»
import Thesis.AlgorithmHelpers
import Thesis.Semantics.kLang.«4_DerivativeAcceptance»


namespace Algorithm

open Expr
open StructuredWords
open kStructuredWords
open kOperators
open kNullabilityLaws
open kDerivatives
open DerCorrectHelpers
open ExprDerivatives
open Nullability
open NullabilityHelpers
open DerCorrect
open AlgorithmHelpers
open kDerAccept
open Steps

-- Definition 5.1.2 (Matching algorithm).
def findAllMatches [DecidableEq α] (r : Expr α n) (w : List α) : List (Nat × Nat) := N (xD w (r))


theorem algorithm_correctness [DecidableEq α] (r : Expr α n) (w : List α) (s : Nat × Nat) :
    s ∈ findAllMatches r w ↔ nullable (xder w (sem r)) s.1 s.2 := by
  have hx : ∀ u, xder w (sem r) u ↔ sem (xD w r) u := by
    intro u; exact xder_correct w r u
  constructor
  · intro h; exact (hx _).mpr ((N_correct _ s).mpr h)
  · intro hn; exact (N_correct _ s).mp ((hx _).mp hn)

theorem algorithm_correctness' [DecidableEq α] (r : Expr α n) (w : List α) (s : Nat × Nat) : s ∈ findAllMatches r w ↔ (sem r) (wordToSWord w s) := by
  refine (algorithm_correctness r w s).trans ((xder_nullable_iff (sem r) w s.1 s.2).trans ?_)
  have key : ∀ u, is_split w s.1 s.2 u ↔ u = wordToSWord w s := by
    obtain ⟨m, la⟩ := s
    intro u
    constructor
    · rintro ⟨rfl, hc⟩
      match u with
      | .left ⟨x, xs⟩ main la' =>
        simp [final_counts] at hc; obtain ⟨rfl, rfl⟩ := hc
        simp [wordToSWord, word_to_list, toList]
        have e1 : min la'.length ((xs.length + (main.length + la'.length)) + 1) = la'.length := by omega
        have e2 : @HSub.hSub Nat Nat Nat _ ((xs.length + (main.length + la'.length)) + 1) la'.length = (xs.length + main.length) + 1 := by omega
        have e3 : min main.length ((xs.length + main.length) + 1) = main.length := by omega
        have e4 : @HSub.hSub Nat Nat Nat _ ((xs.length + (main.length + la'.length)) + 1) (la'.length + main.length) = xs.length + 1 := by omega
        simp [e1, e2, e3, e4, Nat.add_right_comm]
      | .middle mc ⟨y, ys⟩ la' =>
        simp [final_counts, toList] at hc; obtain ⟨rfl, rfl⟩ := hc
        simp [wordToSWord, word_to_list, toList]
        have e1 : min la'.length ((ys.length + la'.length) + 1) = la'.length := by omega
        have e2 : @HSub.hSub Nat Nat Nat _ ((ys.length + la'.length) + 1) la'.length = ys.length + 1 := by omega
        have e3 : min (mc + (ys.length + 1)) (ys.length + 1) = ys.length + 1 := by omega
        have e4 : @HSub.hSub Nat Nat Nat _ ((ys.length + la'.length) + 1) (la'.length + (ys.length + 1)) = 0 := by omega
        have e5 : @HSub.hSub Nat Nat Nat _ (mc + (ys.length + 1)) (ys.length + 1) = mc := by omega
        simp [e1, e2, e3, e4, e5]
      | .right mc lac la' =>
        simp [final_counts] at hc; obtain ⟨rfl, rfl⟩ := hc
        simp [wordToSWord, word_to_list]
    · rintro rfl
      simp [wordToSWord]
      generalize hA : min la w.length = A
      generalize hB : min m (w.length.sub A) = B
      generalize hC : w.length.sub (A + B) = C
      simp [Nat.sub_eq] at hB hC ⊢
      split
      · rename_i x xs h
        have hl := congrArg List.length h
        simp at hl
        simp [is_split, word_to_list, final_counts, toList]
        refine ⟨?_, by omega, by omega⟩
        simp [← List.cons_append, ← h, ← List.drop_drop, List.take_append_drop]
      · rename_i y ys h₁ h₂
        have hl₁ := congrArg List.length h₁
        have hl₂ := congrArg List.length h₂
        simp at hl₁ hl₂
        have hC0 : C = 0 := by exact (hl₁.symm.trans hC).symm
        subst hC0
        simp [is_split, word_to_list, final_counts, toList]
        exact ⟨by simp [← List.cons_append, ← h₂, hl₁], by omega, by omega⟩
      · rename_i h₁ h₂
        have hl₁ := congrArg List.length h₁
        have hl₂ := congrArg List.length h₂
        simp at hl₁ hl₂
        have hC0 : C = 0 := by exact (hl₁.symm.trans hC).symm
        have hB0 : B = 0 := by omega
        subst hC0 hB0; simp at *
        simp [is_split, word_to_list, final_counts, hC]; omega
  constructor
  · intro ⟨u, hs, hu⟩
    rw [(key u).mp hs] at hu; exact hu
  · intro h
    exact ⟨_, (key _).mpr rfl, h⟩


end Algorithm
