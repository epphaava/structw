import Thesis.Syntax.«1_Expressions»
import Thesis.Syntax.«2_Derivatives»
import Thesis.Syntax.Helpers.«3_DerivativeCorrectness»
import Thesis.Semantics.kLang.«9_NullabilityLaws»
import Thesis.Syntax.Helpers.«4_Nullability»


namespace Nullability

open SRegex
open StructuredWords
open kStructuredWords
open kOperators
open kDerivatives
open kNullabilityLaws
open DerCorrectHelpers
open SRegexDerivatives
open Steps
open NullabilityHelpers




def N {α} (r : SRegex α n) : List Steps :=
  match r with
  | .empty => []
  | .unit ss _ => ss
  | .top ss _ => ss
  | .symbol _ _ _ => []
  | .plus r₁ r₂ => N r₁ ++ N r₂
  | .intersection r₁ r₂ => (N r₁).filter fun s => (N r₂).contains s
  | .complement r₁ r₂ => (N r₁).filter fun s => !(N r₂).contains s
  | .mult r₁ r₂ => concatN (N r₁) (N r₂)
  | .star r b => starN (N r) (max (Steps.maxSum (N r)) (Steps.maxSum (N b)) + 1) (N b)
  | .lb r => (N r).filterMap λ s => if s.m = n - s.la then some ⟨0, s.la⟩ else none
  | .la r => (N r).filterMap λ s => if s.la = 0 then some ⟨0, s.m⟩ else none


theorem N_correct [DecidableEq α] (r : SRegex α n) (s : Steps) : nullable (sem r) s.m s.la ↔ s ∈ N r := by
  induction r generalizing s with
  | empty => simp [nullable, sem, N, empty, Operators.empty]
  | unit ss hs =>
    simp only [nullable, sem, atom_iff, sem.steps]
    constructor
    · intro ⟨t, ht, hm, hla, _⟩
      obtain ⟨_, _⟩ := s; obtain ⟨_, _⟩ := t
      simp at hm hla; subst hm hla; exact ht
    · intro h; exact ⟨s, h, rfl, rfl, by simp [unit, Operators.unit, word_steps]⟩
  | top ss hs =>
    constructor
    . intro ⟨t, ht, hm, hla, _⟩
      obtain ⟨_, _⟩ := s; obtain ⟨_, _⟩ := t
      simp at hm hla; subst hm hla; exact ht
    . intro h; exact ⟨s, h, rfl, rfl, by simp [top, word_steps]⟩
  | symbol b ss hs => simp [nullable, sem, atom_iff, sem.steps, N, kOperators.symb, Operators.symb]
  | plus r₁ r₂ ih₁ ih₂ => simp [sem, N]; exact (nullable_union _ _).trans (or_congr (ih₁ s) (ih₂ s))
  | intersection r₁ r₂ ih₁ ih₂ => simp [sem, N]; exact (nullable_intersection _ _).trans (and_congr (ih₁ s) (ih₂ s))
  | complement r₁ r₂ ih₁ ih₂ => simp [sem, N]; exact (nullable_diff _ _).trans (and_congr (ih₁ s) (not_congr (ih₂ s)))
  | mult r₁ r₂ ih₁ ih₂ =>
    simp [sem, N, nullable_concat, mem_concatN]
    constructor
    . intro ⟨mc₁, mc₂, hmc, h₁, h₂⟩
      let s₁ : Steps := ⟨mc₁, mc₂ + s.la⟩
      let s₂ : Steps := ⟨mc₂, s.la⟩
      obtain ⟨_, _⟩ := s
      exact ⟨s₁, (ih₁ s₁).mp h₁, s₂, (ih₂ s₂).mp h₂, by simp [compose, s₁, s₂] at ⊢ hmc; exact hmc.symm⟩
    . intro ⟨s₁, h₁, s₂, h₂, hc⟩
      obtain ⟨hs₁, hs₂⟩ := compose_sum hc
      obtain ⟨hsla₁, rfl⟩ := compose_eq.mp hc
      simp [stepsSum] at hs₁ hs₂
      refine ⟨s₁.m, s₂.m, rfl, ?_, (ih₂ s₂).mpr h₂⟩
      have ih₁ := (ih₁ s₁).mpr h₁
      rw [hsla₁] at ih₁; exact ih₁
  | star r b ihr ihb =>
    simp only [N, sem]
    have hnr : ∀ t ∈ N r, t.stepsSum ≤ n := λ t ht => (sem r).2 _ ((ihr t).mpr ht)
    have hnb : ∀ t ∈ N b, t.stepsSum ≤ n := λ t ht => (sem b).2 _ ((ihb t).mpr ht)
    by_cases hs : s.stepsSum ≤ n
    · exact star_N _ _ _ _ (λ t _ => ihr t) (λ t _ => ihb t) hnr s hs
    · constructor
      · intro h
        have := (star (sem r) (sem b)).2 _ h
        simp [word_steps, stepsSum] at this hs; omega
      · intro h
        have := (starN_induct (N r) (λ t => t.stepsSum ≤ n) ?_ _ (N b) hnb s h); contradiction
        intro s₁ _ _ h₁ _ hc
        rw [← (compose_sum hc).1]; exact hnr s₁ h₁
  | lb r ih =>
    simp [sem, N, nullable_lookbehind]
    constructor
    . intro ⟨hm, h⟩; exact ⟨⟨n - s.la, s.la⟩, (ih ⟨n - s.la, s.la⟩).mp h, by obtain ⟨_, _⟩ := s; simp at ⊢ hm; exact hm.symm⟩
    . intro ⟨t, ht, htm, hla⟩; obtain ⟨hmm, hla⟩ := hla; exact ⟨by simp, by rw [← htm]; exact (ih t).mpr ht⟩
  | la r ih =>
    simp [sem, N, nullable_lookahead, List.mem_filterMap]
    constructor
    · intro ⟨hm, h⟩
      exact ⟨⟨s.la, 0⟩, (ih ⟨s.la, 0⟩).mp h, by obtain ⟨_, _⟩ := s; simp at hm; simp [hm]⟩
    · intro ⟨⟨sm, sla⟩, hs, ⟨hla, hm⟩⟩
      simp at hla hm
      subst hla hm
      exact ⟨rfl, (ih ⟨sm, 0⟩).mpr hs⟩

end Nullability
