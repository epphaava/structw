import Thesis.Semantics.kLang.«1_StructuredWords»
import Thesis.Semantics.kLang.«2_Operators»

namespace Expr

open StructuredWords
open kStructuredWords
open kOperators


-- Definition 4.1.1 (Regular Exprestepsion syntax).
structure Steps where
  m  : Nat := 0
  la : Nat := 0
deriving Repr, DecidableEq

open Steps
inductive Expr (α : Type) : Nat →  Type
| empty {n} : Expr α n
| unit₁ {n} : Expr α n
| unit₂ {n} : Expr α n
| unit {n} : Expr α n
--| top {n} : Expr α n
| symbol {n} : α → Expr α n
| plus : Expr α n → Expr α n → Expr α n
| intersection : Expr α n → Expr α n → Expr α n
| complement : Expr α n → Expr α n → Expr α n
| mult : Expr α n → Expr α n → Expr α n
| star : Expr α n → Expr α n → Expr α n
| la : Expr α n → Expr α n
| lb : Expr α n → Expr α n
| mStep : Expr α n → Expr α (n.succ)
| laStep : Expr α n → Expr α (n.succ)


notation "∅" => Expr.empty
notation "I₁" => Expr.unit₁
notation "I₂" => Expr.unit₂
notation "I" => Expr.unit
--notation "T" => Expr.top
prefix:max "#" => Expr.symbol
infixr:30 " + " => Expr.plus
infixl:55 " & " => Expr.intersection
infixl:30 " -" => Expr.complement
infixr:60 " • " => Expr.mult
postfix:max "*" => Expr.star
prefix:max "◁" => Expr.lb
prefix:max "▷" => Expr.la
--prefix:max "↑₁" => Expr.lbStep
prefix:max "↑₂" => Expr.mStep
prefix:max "↑₃" => Expr.laStep


def sem [DecidableEq α] (r : Expr α n): kLang α n :=
  match r with
  | .empty => ∅
  | .unit₁ => I₁
  | .unit₂ => I₂
  | .unit => I
  --| .top => T
  | .symbol a => #a
  | .plus r₁ r₂ => sem r₁ ∪ sem r₂
  | .intersection r₁ r₂ => sem r₁ ∩ sem r₂
  | .complement r₁ r₂ => sem r₁ - sem r₂
  | .mult r₁ r₂ => sem r₁ • sem r₂
  | .star r b => star (sem r) (sem b)
  | .lb r => ◁ (sem r)
  | .la r => ▷ (sem r)
  --| .lbStep r => ↑₁(sem r)
  | .mStep r => ↑₂(sem r)
  | .laStep r => ↑₃(sem r)


end Expr
