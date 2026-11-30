import Thesis.Syntax.«1_Expressions»
import Thesis.Syntax.«2_Derivatives»
import Thesis.Syntax.Helpers.«3_DerivativeCorrectness»
import Thesis.Syntax.«4_Nullability»
import Thesis.Syntax.«3_DerivativeCorrectness»


namespace AlgorithmHelpers

open SRegex
open StructuredWords
open kStructuredWords
open kOperators
open kNullabilityLaws
open DerCorrectHelpers
open SRegexDerivatives
open Nullability
open NullabilityHelpers
open DerCorrect

def wordToSWord (w : List α) (s : Steps) : Word α :=
  let laLen := min s.la w.length
  let mLen := min s.m (Nat.sub w.length laLen)
  let lbLen := Nat.sub w.length (laLen + mLen)
  let lb := w.take lbLen
  let main := (w.drop lbLen).take mLen
  let la := w.drop (lbLen + mLen)
  let mc := Nat.sub s.m mLen
  let lac := Nat.sub s.la laLen
  match lb, main with
  | x :: xs, _ => .left (x, xs) main la
  | [], y :: ys => .middle mc (y, ys) la
  | [], [] => .right mc lac la

end AlgorithmHelpers
