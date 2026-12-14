import Thesis.Semantics.Lang.«1_StructuredWords»

namespace Operators

open StructuredWords

-- Definition 3.3.1 (Structured word concatenation `wc`).

def wc {α} (u v w : Word α) : Prop :=
  match w with
  | .left lb main la =>
    ∃ pref suff, main = pref ++ suff ∧
    u = .left lb pref (suff ++ la) ∧
    v = .left (lb.1, lb.2 ++ pref) suff la
  | .middle mc main la =>
    (∃ pref suff, main.2 = pref ++ suff ∧
    u = .middle mc (main.1, pref) (suff ++ la) ∧
    v = .left (main.1, pref) suff la)
    ∨
    ∃ mc₁ mc₂, mc₁ + mc₂ = mc ∧
    u = .right mc₁ mc₂ (toList main ++ la) ∧
    v = .middle mc₂ main la
  | .right mc lac la =>
    ∃ mc₁ mc₂, mc = mc₁ + mc₂ ∧
    u = .right mc₁ (mc₂ + lac) la ∧
    v = .right mc₂ lac la

-- Definition 3.3.2 (Language operators).
def empty {α} : Lang α := λ _ => False
notation "∅" => empty

def unit₁ : Lang α := λ w =>
  match w with
  | .left _ main _ => main = []
  | .right 0 0 _ =>  True
  | _ => False
notation "I₁" => unit₁

def unit₂ : Lang α := λ w =>
  match w with
  | .right 0 (_ + 1) _ => True
  | _ => False
notation "I₂" => unit₂

/- def top₁ : Lang α := λ w =>
  match w with
  | .left .. => True
  | .middle 0 .. => True
  | .right 0 0 _ =>  True
  | _ => False
notation "T₁" => top₁

def top₂ : Lang α := λ w =>
  match w with
  | .middle (_ + 1) .. => True
  | .right (_ + 1) 0 _ => True
  | _ => False
notation "T₂" => top₂

def top₃ : Lang α := λ w =>
  match w with
  | .right _ (_ + 1) _ => True
  | _ => False
notation "T₃" => top₃

def top : Lang α := λ _ => True
notation "T" => top -/

def symb {α} (a : α) : Lang α := λ w =>
  match w with
  | .left _ main _ => main = [a]
  | .middle 0 (y, []) _ => a = y
  | _ => False
prefix:max "#" => symb

def union (k l : Lang α) : Lang α := λ u =>
  k u ∨ l u
infixr:55 " ∪ " => union

def unit : Lang α := I₁ ∪ I₂
notation "I" => unit

def intersection (k l : Lang α) : Lang α := λ u =>
  k u ∧ l u
infixl:55 " ∩ " => intersection

def complement (k l : Lang α) : Lang α := λ u =>
  k u ∧ ¬ l u
infixl:30 " - " => complement

def concat {α} (k l : Lang α) : Lang α := λ w =>
  ∃ x y, k x ∧ l y ∧ wc x y w
infixr:60 " • " => concat

-- helper operator for star
inductive star_help {α} (l : Lang α) (base : Lang α) : Word α → Prop
| inUnit : ∀ w, base w → star_help l base w
| inConcat :
  ∀ w₁ w₂ w,
  l w₁ →
  star_help l base w₂ →
  wc w₁ w₂ w →
  star_help l base w

def star (l base : Lang α) : Lang α :=
  star_help l base

def lookbehind (l : Lang α) : Lang α := λ w =>
  match w with
  | .left lb [] la => ∃ lbc, l (.middle lbc lb la)
  | .right 0 lac la => ∃ lbc, l (.right lbc lac la)
  | _ => False
prefix:max "◁" => lookbehind

def lookahead (l : Lang α) : Lang α := λ w =>
  match w with
  | .left lb [] la => l (.left lb la [])
  | .right 0 lac la =>
    match la with
    | [] => l (.right lac 0 [])
    | z :: zs => l (.middle lac (z, zs) [])
  | _ => False
prefix:max "▷" => lookahead

def lbStep (l : Lang α) : Lang α := l
prefix:max "↑₁" => lbStep

def matchStep (l : Lang α) : Lang α := λ w =>
  match w with
  | .middle (.succ mcount) main la => l (.middle mcount main la)
  | .right (.succ mcount) mc la => l (.right mcount mc la)
  | _ => False
prefix:max "↑₂" => matchStep

def laStep (l : Lang α) : Lang α := λ w =>
  match w with
  | .right mcount (.succ lacount) la => l (.right mcount lacount la)
  | _ => False
prefix:max "↑₃" => laStep

def top : Lang α := λ _ => True
notation "T" => top

theorem foldr_symb {alph : List α} {B : Lang α} {a : α} {w : Word α}
    (ha : a ∈ alph) (h : (#a) w) : (alph.foldr (λ a acc => (#a) ∪ acc) B) w := by
  induction alph with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | h'
    · exact Or.inl h
    · exact Or.inr (ih h')

theorem foldr_base {alph : List α} {B : Lang α} {w : Word α}
    (h : B w) : (alph.foldr (λ a acc => (#a) ∪ acc) B) w := by
  induction alph with
  | nil => exact h
  | cons _ _ ih => exact Or.inr ih

theorem unit_right0 (n : Nat) (la : List α) : I (Word.right 0 n la) := by
  cases n with
  | zero => exact Or.inl trivial
  | succ => exact Or.inr trivial

-- The star lemmas below work under a step bound `n`, so that kLang can reuse them.

theorem star_left (n : Nat) (L B : Lang α) (hs : ∀ a w, (#a) w → L w)
    (hb : ∀ w, word_steps w ≤ n → I w → B w) :
    ∀ main (lb : NEList α) la, star L B (.left lb main la) := by
  intro main
  induction main with
  | nil => intro lb la; exact star_help.inUnit _ (hb _ (Nat.zero_le n) (Or.inl rfl))
  | cons x xs ih =>
    intro lb la
    exact star_help.inConcat (.left lb [x] (xs ++ la)) (.left (lb.1, lb.2 ++ [x]) xs la) _
      (hs x _ rfl) (ih _ _) ⟨[x], xs, rfl, rfl, rfl⟩

theorem star_right (n : Nat) (L B : Lang α) (hm : ∀ w, word_steps w ≤ n → (↑₂ I) w → L w)
    (hb : ∀ w, word_steps w ≤ n → I w → B w) :
    ∀ mc lac (la : List α), mc + lac ≤ n → star L B (.right mc lac la) := by
  intro mc
  induction mc with
  | zero => intro lac la h; exact star_help.inUnit _ (hb _ h (unit_right0 lac la))
  | succ k ih =>
    intro lac la h
    exact star_help.inConcat (.right 1 (k + lac) la) (.right k lac la) _
      (hm _ (show 1 + (k + lac) ≤ n by omega) (unit_right0 _ _)) (ih _ _ (by omega))
      ⟨1, k, by omega, rfl, rfl⟩

theorem star_middle (n : Nat) (L B : Lang α) (hs : ∀ a w, (#a) w → L w)
    (hm : ∀ w, word_steps w ≤ n → (↑₂ I) w → L w) (hb : ∀ w, word_steps w ≤ n → I w → B w) :
    ∀ mc (main : NEList α) la, mc ≤ n → star L B (.middle mc main la) := by
  intro mc
  induction mc with
  | zero =>
    intro ⟨y, ys⟩ la _
    exact star_help.inConcat (.middle 0 (y, []) (ys ++ la)) (.left (y, []) ys la) _
      (hs y _ rfl) (star_left n L B hs hb _ _ _) (Or.inl ⟨[], ys, rfl, rfl, rfl⟩)
  | succ k ih =>
    intro main la h
    exact star_help.inConcat (.right 1 k (toList main ++ la)) (.middle k main la) _
      (hm _ (show 1 + k ≤ n by omega) (unit_right0 _ _)) (ih _ _ (by omega))
      (Or.inr ⟨1, k, by omega, rfl, rfl⟩)

theorem top_star (alph : List α) (halph : ∀ a, a ∈ alph) :
    star (alph.foldr (λ a acc => (#a) ∪ acc) (↑₂ I)) I ≐ T := by
  intro w
  refine ⟨λ _ => trivial, λ _ => ?_⟩
  -- no bound in Lang: use the word's own step count
  have hs : ∀ a v, (#a) v → (alph.foldr (λ a acc => (#a) ∪ acc) (↑₂ I)) v :=
    λ a _ h => foldr_symb (halph a) h
  have hm : ∀ v, word_steps v ≤ w.word_steps → (↑₂ I) v →
      (alph.foldr (λ a acc => (#a) ∪ acc) (↑₂ I)) v :=
    λ _ _ h => foldr_base h
  have hb : ∀ v : Word α, word_steps v ≤ w.word_steps → (I : Lang α) v → (I : Lang α) v :=
    λ _ _ h => h
  cases w with
  | left lb main la => exact star_left _ _ _ hs hb main lb la
  | middle mc main la => exact star_middle _ _ _ hs hm hb mc main la (Nat.le_refl _)
  | right mc lac la => exact star_right _ _ _ hm hb mc lac la (Nat.le_refl _)

end Operators
