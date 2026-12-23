import Target
import DesBridge
open Middle31 D5.S3.Combinatorics.Graph.CayleyGraphs
open FokamSouopBitjokaDesargues
theorem wishpool_solution : wishpool_target_prop := by
  intro A inst fin S hz hn hc f he
  let g : V ↪ A := (⟨vertex,vertexInj⟩ : V ↪ DesarguesVertex).trans f
  have hneg (s : A) (hs : s ∈ S) := (hn s).mp hs
  have hadj (u v : V) : desargues.Adj u v ↔ g v - g u ∈ S := by
    by_cases e : v = u
    · subst v; simp [hz]
    exact (corresponds u v).trans (he _ _ (vertexInj.ne e))
  let e : desargues ↪g SimpleGraph.addCayley (S : Set A) :=
    ⟨g,fun {u v} => (CayleySquare.cayley_adj_iff (S : Set A) hz hneg _ _).trans (hadj u v).symm⟩
  simp only [Prod.mk.injEq] at hc
  rcases hc with ⟨ha,hs⟩|⟨ha,hs⟩|⟨ha,hs⟩
  · exact (FokamSouopBitjokaDesarguesDegreeFive.result A (by rwa [Nat.card_eq_fintype_card]) S hz hneg hs).false e
  · exact (FokamSouopBitjokaDesargues.result A (by rwa [Nat.card_eq_fintype_card]) S hz hneg hs).false e
  · exact primeCase A ha S hz hneg hs g hadj
