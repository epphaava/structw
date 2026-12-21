import Thesis.Syntax.«1_Expressions»
import Thesis.Syntax.«2_Derivatives»
import Thesis.Syntax.Helpers.«3_DerivativeCorrectness»
import Thesis.Semantics.kLang.«9_NullabilityLaws»
import Thesis.Syntax.Helpers.«4_Nullability»


namespace Nullability

open Expr
open StructuredWords
open kStructuredWords
open kOperators
open kDerivatives
open kNullabilityLaws
open DerCorrectHelpers
open ExprDerivatives
open Steps
open NullabilityHelpers

/- inductive MatchSet (n : Nat) : Type
| inl : List (Nat × Nat) → MatchSet n
| inr : List (Nat × Nat) → MatchSet n
deriving Repr

namespace MatchSet
abbrev included : List (Nat × Nat) → MatchSet n := MatchSet.inl
abbrev excluded : List (Nat × Nat) → MatchSet n := MatchSet.inr
end MatchSet

instance : Membership (Nat × Nat) (MatchSet n) where
  mem m ij :=
    (ij.1 + ij.2 : Nat) ≤ n ∧
    match m with
    | MatchSet.inl included => ij ∈ included
    | MatchSet.inr excluded => ij ∉ excluded

def matchesOfPlus (m₁ m₂ : MatchSet n) : MatchSet n :=
  match m₁ with
  | .inl included₁ =>
    match m₂ with
    | .inl included₂ => .included (included₁ ++ included₂)
    | .inr excluded₂ => .excluded (excluded₂.filter (λ n => !(List.elem n included₁)))
  | .inr excluded₁ =>
    match m₂ with
    | .inl included₂ => .excluded (excluded₁.filter (λ n => !(List.elem n included₂)))
    | .inr excluded₂ => .excluded (excluded₁.filter (λ n => List.elem n excluded₂))

def matchesOfIntersection (m₁ m₂ : MatchSet n) : MatchSet n :=
  match m₁ with
  | .inl included₁ =>
    match m₂ with
    | .inl included₂ => .included (included₁.filter (λ n => List.elem n included₂))
    | .inr excluded₂ => .included (included₁.filter (λ n => !(List.elem n excluded₂)))
  | .inr excluded₁ =>
    match m₂ with
    | .inl included₂ => .included (included₂.filter (λ n => !(List.elem n excluded₁)))
    | .inr excluded₂ => .excluded (excluded₁ ++ excluded₂)

def matchesOfComplement (m₁ m₂ : MatchSet n) : MatchSet n :=
  match m₁ with
  | .inl included₁ =>
    match m₂ with
    | .inl included₂ => .included (included₁.filter (λ n => !(List.elem n included₂)))
    | .inr excluded₂ => .included (included₁.filter (λ n => List.elem n excluded₂))
  | .inr excluded₁ =>
    match m₂ with
    | .inl included₂ => .excluded (excluded₁ ++ included₂)
    | .inr excluded₂ => .included (excluded₂.filter (λ n => !(List.elem n excluded₁)))

def matchesOfMult (m₁ m₂ : MatchSet n) : MatchSet n :=
  match m₁ with
  | .inl included₁ =>
    match m₂ with
    | .inl included₂ =>
      .included (included₁.flatMap λ (mc₁, lac₁) =>
        (included₂.filter λ (mc₂, lac) => lac₁ == mc₂ + lac).map λ (mc₂, lac) => (mc₁ + mc₂, lac))
    | .inr excluded₂ =>
      .included (included₁.flatMap λ (mc₁, lac₁) =>
        ((List.range (lac₁ + 1)).filter λ mc₂ => !(List.elem (mc₂, lac₁ - mc₂) excluded₂)).map
          λ mc₂ => (mc₁ + mc₂, lac₁ - mc₂))
  | .inr excluded₁ =>
    match m₂ with
    | .inl included₂ =>
      .included (included₂.flatMap λ (mc₂, lac) =>
        ((List.range (n + 1)).filter λ mc₁ => !(List.elem (mc₁, mc₂ + lac) excluded₁)).map
          λ mc₁ => (mc₁ + mc₂, lac))
    | .inr excluded₂ =>
      let candidates := excluded₂ ++ excluded₁.flatMap λ (_, lac₁) =>
        (List.range (lac₁ + 1)).map λ mc => (mc, lac₁ - mc)
      .excluded (candidates.filter λ (mc, lac) => (List.range (mc + 1)).all λ mc₁ =>
        List.elem (mc₁, (mc - mc₁) + lac) excluded₁ || List.elem (mc - mc₁, lac) excluded₂)

def matchesOfStar (rm bm : MatchSet n) : MatchSet n :=
  sorry

def matchesOfla (m : MatchSet n) : MatchSet n :=
  match m with
  | .inl included => if 0 ∈ included then .included [0] else .included []
  | .inr excluded => if 0 ∈ excluded then .included [] else .included [0]

def matchesOflb (m : MatchSet n) : MatchSet n :=
  sorry

def matchesOfmStep (m : MatchSet n) : MatchSet n.succ :=
  match m with
  | .inl included => .included (included.map Nat.succ)
  | .inr excluded => .excluded (0 :: excluded.map Nat.succ)

def matchesOflaStep (m : MatchSet n) : MatchSet n.succ :=
  match m with
  | .inl included => .included (included.map Nat.succ)
  | .inr excluded => .excluded (0 :: excluded.map Nat.succ) -/

def N {α} (r : Expr α n) : List (Nat × Nat) :=
  match r with
  | .empty => []
  | .unit₁ => [(0, 0)]
  | .unit₂ => (List.range n).map λ lac => (0, lac + 1)
  | .unit => (List.range (n+1)).map λ lac => (0, lac)
  | .top => (List.range (n+1)).flatMap λ mc => (List.range ((n - mc) + 1)).map λ lac => (mc, lac)
  | .symbol _ => []
  | .plus r₁ r₂ => (N r₁) ++ (N r₂)
  | .intersection r₁ r₂ => (N r₁).filter (λ p => p ∈ (N r₂))
  | .complement r₁ r₂ => (N r₁).filter (λ p => p ∉ (N r₂))
  | .mult r₁ r₂ =>  ((N r₁).flatMap λ (mc₁, lac₁) => ((N r₂).filter λ (mc₂, lac₂) => lac₁ == mc₂ + lac₂).map λ (mc₂, lac₂) => (mc₁ + mc₂, lac₂))
  | .star r b => n.repeat (λ acc => (N b) ++ ((N r).flatMap λ (mc₁, lac₁) => (acc.filter λ (mc₂, lac₂) => lac₁ == mc₂ + lac₂).map λ (mc₂, lac₂) => (mc₁ + mc₂, lac₂))) (N b)
  | .lb r => ((N r).filter (λ p => Nat.add p.1 p.2 = n)).map (λ p => (0, p.2))
  | .la r => ((N r).filter (λ p => p.2 = 0)).map (λ p => (0, p.1))
  --| .lbStep r => N r
  | .mStep r => (N r).map (λ p => (p.1.succ, p.2))
  | .laStep r => (N r).map (λ p => (p.1, p.2.succ))


theorem N_correct [DecidableEq α] (r : Expr α n) (s : Nat × Nat) : nullable (sem r) s.1 s.2 ↔ s ∈ N r := by
  induction r generalizing s with
  | empty => simp [nullable, sem, N, empty, Operators.empty]
  | unit₁ =>
    obtain ⟨mc, lac⟩ := s
    cases mc <;> cases lac <;> simp [nullable, sem, N, unit₁, Operators.unit₁, word_steps]
  | unit₂ =>
    obtain ⟨mc, lac⟩ := s
    cases mc <;> cases lac <;> simp [nullable, sem, N, unit₂, Operators.unit₂, word_steps] <;> omega
  | unit =>
    obtain ⟨mc, lac⟩ := s
    simp only [sem]
    rw [nullable_unit]
    simp [N]
    omega
  | top =>
    simp [nullable, sem, N, top, word_steps];
    exact ⟨λ h => ⟨s.1, by omega, s.2, by omega, rfl⟩, λ ⟨mc, hmc, lac, hlac, hs⟩ => by subst hs; simp; omega⟩
  | symbol b => simp [nullable, sem, N, symb, Operators.symb]
  | plus r₁ r₂ ih₁ ih₂ => simp [sem, N]; exact (nullable_union _ _).trans (or_congr (ih₁ s) (ih₂ s))
  | intersection r₁ r₂ ih₁ ih₂ => simp [sem, N]; exact (nullable_intersection _ _).trans (and_congr (ih₁ s) (ih₂ s))
  | complement r₁ r₂ ih₁ ih₂ => simp [sem, N]; exact (nullable_diff _ _).trans (and_congr (ih₁ s) (not_congr (ih₂ s)))
  | mult r₁ r₂ ih₁ ih₂ =>
    simp [nullable, sem, N, word_steps];
    constructor
    . rintro ⟨_, _, hr₁, hr₂, mc₁, mc₂, hmc, rfl, rfl⟩
      exact ⟨mc₁, (mc₂ + s.2), (ih₁ (mc₁, (mc₂ + s.2))).mp hr₁, mc₂, s.2, ⟨(ih₂ (mc₂, s.2)).mp hr₂, rfl⟩, Prod.ext hmc.symm rfl⟩
    . rintro ⟨mc₁, lac₁, hr₁, mc₂, lac₂, ⟨hr₂, rfl⟩, rfl⟩
      exact ⟨.right mc₁ (mc₂ + lac₂) [], .right mc₂ lac₂ [], (ih₁ (mc₁, (mc₂ + lac₂))).mpr hr₁, (ih₂ (mc₂, lac₂)).mpr hr₂, mc₁, mc₂, rfl, rfl, rfl⟩
  | star r b ihr ihb =>
    simp [nullable, sem, N, word_steps];
    constructor
    . intro h
      have hn := (star (sem r) (sem b)).2 _ h
      simp [word_steps] at hn
      have key : ∀ w, Operators.star_help (sem r).1 (sem b).1 w → ∀ t : Nat × Nat, w = .right t.1 t.2 [] → ∀ k, t.1 ≤ k →
          t ∈ Nat.repeat (λ acc => (N b) ++ ((N r).flatMap λ (mc₁, lac₁) => (acc.filter λ (mc₂, lac₂) => lac₁ == mc₂ + lac₂).map λ (mc₂, lac₂) => (mc₁ + mc₂, lac₂))) k (N b) := by
        intro w h
        induction h with
        | inUnit w hb =>
          rintro t rfl k _
          cases k with
          | zero => exact (ihb t).mp hb
          | succ k => exact List.mem_append.mpr (.inl ((ihb t).mp hb))
        | inConcat w₁ w₂ w hw₁ hw₂ hwc ih =>
          rintro t rfl k hk
          obtain ⟨mc₁, mc₂, hmc, rfl, rfl⟩ := hwc
          cases mc₁ with
          | zero =>
            have ht : (mc₂, t.2) = t := Prod.ext (by simp at hmc ⊢; omega) rfl
            exact ht ▸ ih (mc₂, t.2) rfl k (by simp; omega)
          | succ m =>
            cases k with
            | zero => omega
            | succ k =>
              have hr := (ihr (_, _)).mp hw₁
              have ht := ih (mc₂, t.2) rfl k (by simp; omega)
              refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨_, hr, List.mem_map.mpr ⟨(mc₂, t.2), List.mem_filter.mpr ⟨ht, by simp⟩, ?_⟩⟩))
              exact Prod.ext hmc.symm rfl
      exact key _ h s rfl _ (by omega)
    . intro h
      have key : ∀ k, ∀ t : Nat × Nat,
          t ∈ Nat.repeat (λ acc => (N b) ++ ((N r).flatMap λ (mc₁, lac₁) => (acc.filter λ (mc₂, lac₂) => lac₁ == mc₂ + lac₂).map λ (mc₂, lac₂) => (mc₁ + mc₂, lac₂))) k (N b) →
          Operators.star_help (sem r).1 (sem b).1 (.right t.1 t.2 []) := by
        intro k
        induction k with
        | zero => intro t ht; exact .inUnit _ ((ihb t).mpr ht)
        | succ k ih =>
          intro t ht
          rcases List.mem_append.mp ht with hb | hc
          · exact .inUnit _ ((ihb t).mpr hb)
          · obtain ⟨⟨mc₁, lac₁⟩, hr, hc⟩ := List.mem_flatMap.mp hc
            obtain ⟨⟨mc₂, lac₂⟩, hf, rfl⟩ := List.mem_map.mp hc
            obtain ⟨ha, hl⟩ := List.mem_filter.mp hf
            simp at hl
            subst hl
            exact .inConcat _ _ _ ((ihr (_, _)).mpr hr) (ih _ ha) ⟨mc₁, mc₂, rfl, rfl, rfl⟩
      exact key _ s h
  | lb r ih =>
    obtain ⟨mc, lac⟩ := s
    cases mc <;> simp [nullable, sem, N, word_steps, lookbehind];
    rename_i n
    exact ⟨λ h => ⟨_, (ih (_, lac)).mp h, by have hb := (sem r).2 _ h; simp [word_steps] at hb; omega⟩, λ ⟨mc, hr, hn⟩ => by subst hn; rw [Nat.add_sub_cancel]; exact (ih (mc, lac)).mpr hr⟩
  | la r ih =>
    obtain ⟨mc, lac⟩ := s
    cases mc <;> simp [nullable, sem, N, word_steps, lookahead, Operators.lookahead];
    exact ih (lac, 0)
  --| lbStep r ih => exact ih s
  | mStep r ih =>
    obtain ⟨mc, lac⟩ := s
    cases mc <;> simp [nullable, sem, N, matchStep, Operators.matchStep]
    rename_i mc
    exact ih (mc, lac)
  | laStep r ih =>
    obtain ⟨mc, lac⟩ := s
    cases lac <;> simp [nullable, sem, N, laStep, Operators.laStep]
    rename_i lac
    exact ih (mc, lac)


theorem N'' [DecidableEq α] (r : Expr α n) (s : Nat × Nat) (h : s ∈ N r) : (s.1 + s.2 : Nat) ≤ n := by
  have := (sem r).2 _ ((N_correct r s).mpr h)
  simpa [word_steps] using this


theorem N''' (r : Expr α n) : ∀ p ∈ N r, (p.1 + p.2 : Nat) ≤ n := by
  induction r with
  | empty => simp [N]
  | unit₁ => simp [N]
  | unit₂ => simp [N]; omega
  | unit => simp [N]; omega
  | top => simp [N]; omega
  | symbol _ => simp [N]
  | plus r₁ r₂ ih₁ ih₂ =>
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact ih₁ p h
    · exact ih₂ p h
  | intersection r₁ r₂ ih₁ _ => intro p hp; exact ih₁ p (List.mem_filter.mp hp).1
  | complement r₁ r₂ ih₁ _ => intro p hp; exact ih₁ p (List.mem_filter.mp hp).1
  | mult r₁ r₂ ih₁ _ =>
    intro p hp
    obtain ⟨⟨mc₁, lac₁⟩, h₁, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨⟨mc₂, lac₂⟩, hf, rfl⟩ := List.mem_map.mp hp
    have hl : lac₁ = mc₂ + lac₂ := by simpa using (List.mem_filter.mp hf).2
    have := ih₁ _ h₁
    simp at this ⊢; omega
  | @star m r b ihr ihb =>
    have key : ∀ k, ∀ p ∈ Nat.repeat (λ acc => (N b) ++ ((N r).flatMap λ (mc₁, lac₁) =>
        (acc.filter λ (mc₂, lac₂) => lac₁ == mc₂ + lac₂).map λ (mc₂, lac₂) => (mc₁ + mc₂, lac₂))) k (N b),
        (p.1 + p.2 : Nat) ≤ m := by
      intro k
      cases k with
      | zero => exact ihb
      | succ k =>
        intro p hp
        rcases List.mem_append.mp hp with h | h
        · exact ihb p h
        · obtain ⟨⟨mc₁, lac₁⟩, h₁, hp⟩ := List.mem_flatMap.mp h
          obtain ⟨⟨mc₂, lac₂⟩, hf, rfl⟩ := List.mem_map.mp hp
          have hl : lac₁ = mc₂ + lac₂ := by simpa using (List.mem_filter.mp hf).2
          have := ihr _ h₁
          simp at this ⊢; omega
    exact key _
  | lb r ih =>
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have := ih q (List.mem_filter.mp hq).1
    simp; omega
  | la r ih =>
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have := ih q (List.mem_filter.mp hq).1
    have h0 : q.2 = 0 := by simpa using (List.mem_filter.mp hq).2
    simp; omega
  | mStep r ih =>
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have := ih q hq
    simp; omega
  | laStep r ih =>
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have := ih q hq
    simp; omega



end Nullability
