import Mathlib

abbrev DesarguesVertex :=
  {s : Finset (Fin 5) // s.card = 2 ∨ s.card = 3}

def desarguesAdjacent (u v : DesarguesVertex) : Prop :=
  (u.val.card = 2 ∧ v.val.card = 3 ∧ u.val ⊆ v.val) ∨
  (v.val.card = 2 ∧ u.val.card = 3 ∧ v.val ⊆ u.val)

def wishpool_target_prop : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] (S : Finset A),
    0 ∉ S →
    (∀ s : A, s ∈ S ↔ -s ∈ S) →
    ((Fintype.card A, S.card) = (30, 5) ∨
      (Fintype.card A, S.card) = (30, 6) ∨
      (Fintype.card A, S.card) = (31, 6)) →
    ∀ f : DesarguesVertex ↪ A,
      ¬ (∀ u v : DesarguesVertex, u ≠ v →
        (desarguesAdjacent u v ↔ f u - f v ∈ S))
