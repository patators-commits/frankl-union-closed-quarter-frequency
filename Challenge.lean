module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic

@[expose] public section

open Finset Real

universe u

abbrev IsUnionClosed {n : Type*} [DecidableEq n]
    (A : Finset (Finset n)) : Prop :=
  ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A

variable {n : Type*} [DecidableEq n]

noncomputable section

namespace Stage3Shunt

def J (S X : Finset n) := X.filter (fun i => i ∉ S)

def A (F : Finset (Finset n)) (S : Finset n) :=
  F.filter (fun Z => J S Z = Z ∧ Z ∪ S ∉ F)

def T (s : Finset n) (f : Finset n → ℝ) :=
  ∑ X ∈ s.powerset, f X

def Q (s : Finset n) (f : Finset n → ℝ) :=
  T s (fun X => f X ^ 2)

def d (f : Finset n → ℝ) (i : n) (X : Finset n) :=
  if i ∈ X then f X - f (X.erase i) else 0

def D (s : Finset n) (f : Finset n → ℝ) (i : n) := T s (d f i)

def W (s : Finset n) (f : Finset n → ℝ) :=
  ∑ i ∈ s, D s f i ^ 2

def E (s : Finset n) (f : Finset n → ℝ) :=
  ∑ i ∈ s, Q s (d f i)

def N (s : Finset n) : ℝ := s.powerset.card

def L (x : ℝ) := -x * log x

def H (x : ℝ) := L x + L (1-x)

def B (a b : ℝ) := L a + L b - L (a+b)

def lo (i : n) (F : Finset (Finset n)) := F.filter (fun X => i ∉ X)

def hi (i : n) (F : Finset (Finset n)) := F.filter (fun X => i ∈ X)

def r (F : Finset (Finset n)) : ℝ := F.card

def C : List n → Finset (Finset n) → Finset n → ℝ
  | [], _, _ => 0
  | i :: l, F, X =>
    (if i ∉ X then B (r (lo i F)) (r (hi i F)) else 0) +
    C l (lo i F) X + C l (hi i F) X

def U (l : List n) (F G : Finset (Finset n)) :=
  ∑ X ∈ G, C l F X

abbrev Join (F G K : Finset (Finset n)) :=
  ∀ X ∈ F, ∀ Y ∈ G, X ∪ Y ∈ K

end Stage3Shunt

variable {F : Finset (Finset n)}

theorem unionClosed_quarter (hu : IsUnionClosed F)
    (hne : ∃ X ∈ F, X.Nonempty) :
    ∃ i : n, F.card ≤ 4 * (F.filter (fun X => i ∈ X)).card := by
  sorry

theorem unionClosed_positive_constant :
    ∃ c : ℝ, 0 < c ∧
      ∀ (ι : Type u) [DecidableEq ι] (B : Finset (Finset ι)),
        IsUnionClosed B → (∃ X ∈ B, X.Nonempty) →
          ∃ i : ι, c * (B.card : ℝ) ≤
            ((B.filter (fun X => i ∈ X)).card : ℝ) := by
  sorry
