import Target
import DesCyclic
import DesFive
namespace Middle31
open Finset D5.S3.Combinatorics.Graph.CayleyGraphs
open FokamSouopBitjokaDesargues

def vertex : V → DesarguesVertex
  | .inl a => ⟨a.val,.inl a.property⟩
  | .inr a => ⟨a.valᶜ,.inr (by simp [card_compl,a.property])⟩

lemma vertexInj : Function.Injective vertex := by
  have cross (a b : Pair) : a.val ≠ b.valᶜ := by
    intro e
    have := congrArg Finset.card e
    simp [a.property,card_compl,b.property] at this
  rintro (a|a) (b|b) h
  · exact congrArg Sum.inl (Subtype.ext (congrArg (fun p : DesarguesVertex => p.val) h))
  · exact (cross a b (congrArg Subtype.val h)).elim
  · exact (cross b a (congrArg Subtype.val h.symm)).elim
  · exact congrArg Sum.inr (Subtype.ext (compl_injective (congrArg Subtype.val h)))

lemma corresponds (a b : V) :
    desargues.Adj a b ↔ desarguesAdjacent (vertex b) (vertex a) := by
  cases a with
  | inl a =>
    cases b with
    | inl b => simp [desargues,desarguesAdjacent,vertex,a.property,b.property]
    | inr b =>
      change Disjoint a.val b.val ↔ _
      simp [desarguesAdjacent,vertex,a.property,b.property,card_compl,subset_compl_iff_disjoint_right]
  | inr a =>
    cases b with
    | inr b => simp [desargues,desarguesAdjacent,vertex,a.property,b.property,card_compl]
    | inl b =>
      change Disjoint a.val b.val ↔ _
      simp [desarguesAdjacent,vertex,a.property,b.property,card_compl,subset_compl_iff_disjoint_left]

theorem primeCase (A : Type) [AddCommGroup A] [Fintype A] (hA : Fintype.card A = 31)
    (S : Finset A) (hz : 0 ∉ S) (hn : ∀ s ∈ S, -s ∈ S) (hs : S.card = 6)
    (f : V ↪ A) (he : ∀ a b, desargues.Adj a b ↔ f b - f a ∈ S) : False := by
  have hcard : Nat.card A = 31 := Nat.card_eq_fintype_card.trans hA
  obtain ⟨a,ha⟩ := exists_prime_addOrderOf_dvd_card (G := A) 31 (by rw [hA])
  have hc := isAddCyclic_of_addOrderOf_eq_card _ (ha.trans hcard.symm)
  have heq : Nonempty (A ≃+ ZMod 31) := by
    have general (n : ℕ) (e : Nat.card A = n) : Nonempty (A ≃+ ZMod n) := by
      subst n
      exact ⟨(zmodAddCyclicAddEquiv hc).symm⟩
    exact general 31 hcard
  obtain ⟨φ⟩ := heq
  let T := S.map φ.toEquiv.toEmbedding
  have memT (v : A) : φ v ∈ T ↔ v ∈ S := by simp [T]
  have hzero : 0 ∉ T := by simpa only [map_zero] using (mt (memT 0).mp hz)
  have hneg (t : R) (ht : t ∈ T) : -t ∈ T := by
    obtain ⟨v, hv, rfl⟩ := mem_map.mp ht
    change -(φ v) ∈ T
    exact (map_neg φ v) ▸ (memT (-v)).mpr (hn v hv)
  refine cyclic T hzero hneg (by rw [show T = S.map _ from rfl,card_map,hs])
    (f.trans φ.toEquiv.toEmbedding) ?_
  intro u v
  change desargues.Adj u v ↔ φ (f v) - φ (f u) ∈ T
  rw [← map_sub,memT,he]
end Middle31
