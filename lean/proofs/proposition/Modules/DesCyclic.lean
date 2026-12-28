import DesSix
import DesFits
namespace Middle31
open Finset
open D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesargues
abbrev V := Pair ⊕ Pair
local instance : Fintype Pair :=
  Fintype.subtype ((univ : Finset (Fin 5)).powersetCard 2) (by simp)
local instance : DecidableRel Petersen.Adj := fun a b =>
  inferInstanceAs (Decidable (Disjoint a.val b.val))
local instance : DecidableRel desargues.Adj := inferInstanceAs
  (DecidableRel Petersen.bipartiteDoubleCover.Adj)

lemma noTriangle (x y z : V) (hy : desargues.Adj x y) (hz : desargues.Adj x z)
    (he : desargues.Adj y z) : False := by
  cases x <;> cases y <;> cases z <;> simp [desargues] at *

lemma common (a b c d : V) (hne : a ≠ b)
    (ac : desargues.Adj a c) (bc : desargues.Adj b c)
    (ad : desargues.Adj a d) (bd : desargues.Adj b d) : c = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [desargues] at *
  all_goals exact petersen_common_unique _ _ hne _ _ ac bc ad bd

theorem cyclic (S : Finset R) (hz : 0 ∉ S) (hn : ∀ t ∈ S, -t ∈ S)
    (hk : S.card = 6) (f : V ↪ R)
    (he : ∀ u v, desargues.Adj u v ↔ f v - f u ∈ S) : False := by
  let D := univ.map f
  have mem (x : R) : x ∈ D ↔ ∃ v, f v = x := by simp [D]
  have adj {a b : V} {t : R} (ht : t ∈ S) (e : f b = f a + t) :
      desargues.Adj a b := (he _ _).mpr (by simpa [e] using ht)
  refine impossible (S:=S) (D:=D) ⟨hz,hn,hk,?_,?_,?_,?_⟩
  · unfold D
    rw [card_map,card_univ]
    exact desargues_order
  · intro x hx
    obtain ⟨a,rfl⟩ := (mem _).mp hx
    rw [← desargues_degree a,eq_comm]
    apply card_bij (fun b _ => f b - f a)
    · intro b hb
      exact mem_filter.mpr ⟨(he a b).mp (mem_filter.mp hb).2,
        (mem _).mpr ⟨b,by simp⟩⟩
    · exact fun _ _ _ _ e => f.injective (sub_left_injective e)
    · intro t ht
      obtain ⟨b,hb⟩ := (mem _).mp (mem_filter.mp ht).2
      exact ⟨b,mem_filter.mpr ⟨mem_univ _,adj (mem_filter.mp ht).1 hb⟩,by simp [hb]⟩
  · intro x hx t ht u hu h1 h2 hd
    obtain ⟨a,rfl⟩ := (mem _).mp hx
    obtain ⟨b,hb⟩ := (mem _).mp h1
    obtain ⟨c,hc⟩ := (mem _).mp h2
    exact noTriangle a c b (adj hu hc) (adj ht hb) ((he _ _).mpr (by simpa [hb,hc] using hd))
  · intro x hx t ht u hu hne hneg h1 h2 h3
    obtain ⟨a,rfl⟩ := (mem _).mp hx
    obtain ⟨b,hb⟩ := (mem _).mp h1
    obtain ⟨c,hc⟩ := (mem _).mp h2
    obtain ⟨d,hd⟩ := (mem _).mp h3
    have had : a ≠ d := by
      intro e; apply hneg
      rw [← e] at hd
      linear_combination -hd
    have eq := common a d b c had (adj ht hb) (adj hu (by rw [hd,hb])).symm
      (adj hu hc) (adj ht (by rw [hd,hc,add_right_comm])).symm
    exact hne (add_left_cancel (hb.symm.trans ((congrArg f eq).trans hc)))
end Middle31
