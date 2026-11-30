import Thesis.Syntax.«1_Expressions»

namespace SRegexDerivatives

open SRegex StructuredWords kStructuredWords kOperators Steps


mutual

def D [DecidableEq α] (a : α) : SRegex α n → SRegex α (n.succ)
  | .empty | .unit _ _ | .lb _ | .la _ => ∅
  | .top ss h => T ↑₂ss (λ s hs => by
      simp [mStep, mStepSingle] at hs; obtain ⟨t, ⟨ht, _⟩, rfl⟩ := hs
      have := h t ht; simp [stepsSum] at this ⊢; omega)
  | .symbol b ss h => if a = b then I ↑₂ss (λ s hs => by
      simp [mStep, mStepSingle] at hs; obtain ⟨t, ⟨ht, _⟩, rfl⟩ := hs
      have := h t ht; simp [stepsSum] at this ⊢; omega) else ∅
  | .plus r₁ r₂ => (D a r₁) + (D a r₂)
  | .intersection r₁ r₂ => (D a r₁) & (D a r₂)
  | .complement r₁ r₂ => (D a r₁) - (D a r₂)
  | .mult r₁ r₂ => ((D a r₁) • (DLB a r₂)) + ((DLA a r₁) • (D a r₂))
  | .star r b => SRegex.star (DLA a r) ((D a b) + ((D a r) • (SRegex.star (DLB a r) (DLB a b))))

def DLB [DecidableEq α] (a : α) : SRegex α n → SRegex α (n.succ)
  | .empty => ∅
  | .unit ss h => I ↑₁ss (λ s hs => by simp [lbStep] at hs; have := h s hs.1; omega)
  | .top ss h => T ↑₁ss (λ s hs => by simp [lbStep] at hs; have := h s hs.1; omega)
  | .symbol b ss h => #b ↑₁ss (λ s hs => by simp [lbStep] at hs; have := h s hs.1; omega)
  | .plus r₁ r₂ => (DLB a r₁) + (DLB a r₂)
  | .intersection r₁ r₂ => (DLB a r₁) & (DLB a r₂)
  | .complement r₁ r₂ => (DLB a r₁) - (DLB a r₂)
  | .mult r₁ r₂ => (DLB a r₁) • (DLB a r₂)
  | .star r b => SRegex.star (DLB a r) (DLB a b)
  | .lb r => ◁ (D a r)
  | .la r => ▷ (DLB a r)

def DLA [DecidableEq α] (a : α) : SRegex α n → SRegex α (n.succ)
  | .empty | .symbol _ _ _=> ∅
  | .unit ss h => I ↑₃ss (λ s hs => by
      simp [Steps.laStep, laStepSingle] at hs; obtain ⟨t, ht, rfl⟩ := hs
      have := h t ht; simp [stepsSum] at this ⊢; omega)
  | .top ss h => T ↑₃ss (λ s hs => by
      simp [Steps.laStep, laStepSingle] at hs; obtain ⟨t, ht, rfl⟩ := hs
      have := h t ht; simp [stepsSum] at this ⊢; omega)
  | .plus r₁ r₂ => (DLA a r₁) + (DLA a r₂)
  | .intersection r₁ r₂ => (DLA a r₁) & (DLA a r₂)
  | .complement r₁ r₂ => (DLA a r₁) - (DLA a r₂)
  | .mult r₁ r₂ => (DLA a r₁) • (DLA a r₂)
  | .star r b => SRegex.star (DLA a r) (DLA a b)
  | .lb r => ◁(DLA a r)
  | .la r => ▷(D a r)

end

def D_word [DecidableEq α] (w : List α) (r : SRegex α n) : SRegex α (n + w.length) :=
  match w with
  | [] => r
  | a :: tl => by rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]; exact D_word tl (D a r)

def DLB_word [DecidableEq α] (w : List α) (r : SRegex α n) : SRegex α (n + w.length) :=
  match w with
  | [] => r
  | a :: tl => by rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]; exact DLB_word tl (DLB a r)

-- Definition 4.2.2 — Iterated lookahead derivative
def DLA_word [DecidableEq α] (w : List α) (r : SRegex α n) : SRegex α (n + w.length) :=
  match w with
  | [] => r
  | a :: tl => by rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]; exact DLA_word tl (DLA a r)

-- Definition 4.2.4 — Iterated existential derivative
def xD [DecidableEq α] (w : List α) (r : SRegex α n) : SRegex α (n + w.length) :=
  match w with
  | [] => r
  | hd :: tl => by rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]; exact xD tl (.plus (.plus (DLB hd r) (D hd r)) (DLA hd r))


end SRegexDerivatives
