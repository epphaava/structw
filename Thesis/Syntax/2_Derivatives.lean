import Thesis.Syntax.«1_Expressions»

namespace ExprDerivatives

open Expr StructuredWords kStructuredWords Steps


mutual

def D [DecidableEq α] (a : α) : Expr α n → Expr α (n.succ)
  | .empty | .unit₁ | .unit₂ | .unit | .lb _ | .la _ | .laStep _ => ∅
  --| .top => ↑₂T - ↑₃T
  | .symbol b => if a = b then ↑₂I₁ else ∅
  | .plus r₁ r₂ => (D a r₁) + (D a r₂)
  | .intersection r₁ r₂ => (D a r₁) & (D a r₂)
  | .complement r₁ r₂ => (D a r₁) - (D a r₂)
  | .mult r₁ r₂ => ((D a r₁) • (DLB a r₂)) + ((DLA a r₁) • (D a r₂))
  | .star r b => (Expr.star (DLA a r) I) • ((D a b) + ((D a r) • (Expr.star (DLB a r) (DLB a b))))
  --| .lbStep r => ↑₁(D a r)
  | .mStep r => ↑₂(D a r)

def DLB [DecidableEq α] (a : α) : Expr α n → Expr α (n.succ)
  | .empty | .unit₂ | .mStep _ | .laStep _ => ∅
  | .unit₁ | .unit => I₁
  --| .top => T - (↑₂T + ↑₃T)
  | .symbol b => #b
  | .plus r₁ r₂ => (DLB a r₁) + (DLB a r₂)
  | .intersection r₁ r₂ => (DLB a r₁) & (DLB a r₂)
  | .complement r₁ r₂ => (DLB a r₁) - (DLB a r₂)
  | .mult r₁ r₂ => (DLB a r₁) • (DLB a r₂)
  | .star r b => .star (DLB a r) (DLB a b)
  | .lb r => ◁ (D a r)
  | .la r => ▷ (DLB a r)
  --| .lbStep r => ↑₁(DLB a r)

def DLA [DecidableEq α] (a : α) : Expr α n → Expr α (n.succ)
  | .empty | .symbol _ => ∅
  | .unit₁ => ↑₃I₁
  | .unit₂ => ↑₃I₂
  | .unit => ↑₃I
  --| .top => ↑₃T
  | .plus r₁ r₂ => (DLA a r₁) + (DLA a r₂)
  | .intersection r₁ r₂ => (DLA a r₁) & (DLA a r₂)
  | .complement r₁ r₂ => (DLA a r₁) - (DLA a r₂)
  | .mult r₁ r₂ => (DLA a r₁) • (DLA a r₂)
  | .star r b => .star (DLA a r) (DLA a b)
  | .lb r => ◁(DLA a r)
  | .la r => ▷(D a r)
  --| .lbStep r => ↑₁(DLA a r)
  | .mStep r => ↑₂(DLA a r)
  | .laStep r => ↑₃(DLA a r)

end

def D_word [DecidableEq α] (w : List α) (r : Expr α n) : Expr α (n + w.length) :=
  match w with
  | [] => r
  | a :: tl => by rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]; exact D_word tl (D a r)

def DLB_word [DecidableEq α] (w : List α) (r : Expr α n) : Expr α (n + w.length) :=
  match w with
  | [] => r
  | a :: tl => by rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]; exact DLB_word tl (DLB a r)

-- Definition 4.2.2 — Iterated lookahead derivative
def DLA_word [DecidableEq α] (w : List α) (r : Expr α n) : Expr α (n + w.length) :=
  match w with
  | [] => r
  | a :: tl => by rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]; exact DLA_word tl (DLA a r)

-- Definition 4.2.4 — Iterated existential derivative
def xD [DecidableEq α] (w : List α) (r : Expr α n) : Expr α (n + w.length) :=
  match w with
  | [] => r
  | hd :: tl => by rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]; exact xD tl (.plus (.plus (DLB hd r) (D hd r)) (DLA hd r))


end ExprDerivatives
