import Mathlib
namespace Middle31
open Finset
abbrev R := ZMod 31
structure Copy (S D : Finset R) : Prop where
  zero : 0 ∉ S
  neg : ∀ t ∈ S, -t ∈ S
  six : S.card = 6
  twenty : D.card = 20
  deg : ∀ x ∈ D, (S.filter fun t => x+t ∈ D).card = 3
  tri : ∀ x ∈ D, ∀ t ∈ S, ∀ u ∈ S, x+t ∈ D → x+u ∈ D → t-u ∉ S
  sq : ∀ x ∈ D, ∀ t ∈ S, ∀ u ∈ S, t ≠ u → t ≠ -u →
    x+t ∈ D → x+u ∈ D → x+t+u ∉ D

variable {S D : Finset R} (h : Copy S D) {s : R}
include h
lemma nonzero (hs : s ∈ S) : s ≠ 0 := by rintro rfl; exact h.zero hs

lemma distinct (hs : s ∈ S) : s ≠ -s := by
  have : ∀ x : R, x = -x → x = 0 := by decide +kernel
  exact fun e => nonzero h hs (this s e)

lemma missing (hs : s ∈ S) (x : R) (hx : x ∈ D) (hy : x+s ∈ D)
    (hz : x+s+s ∈ D ∨ x-s ∈ D) :
    ∃ t ∈ S, t ≠ s ∧ t ≠ -s ∧ x+t ∉ D ∧ x+s+t ∉ D := by
  let A := S.filter fun t => x+t ∈ D
  let B := S.filter fun t => x+s+t ∈ D
  have ha : A.card = 3 := h.deg x hx
  have hb : B.card = 3 := h.deg _ hy
  have hu : s ∈ A := mem_filter.mpr ⟨hs,hy⟩
  have hv : -s ∈ B := mem_filter.mpr ⟨h.neg s hs,by simpa using hx⟩
  have hp : (A ∩ B).Nonempty := by
    rcases hz with hz|hz
    · exact ⟨s,mem_inter.mpr ⟨hu,mem_filter.mpr ⟨hs,hz⟩⟩⟩
    · exact ⟨-s,mem_inter.mpr ⟨mem_filter.mpr ⟨h.neg s hs,by rwa [← sub_eq_add_neg]⟩,hv⟩⟩
  have hc := card_union_add_card_inter A B
  have ht := card_pos.mpr hp
  have hl : (A ∪ B).card < S.card := by rw [h.six]; omega
  obtain ⟨t,ht,hn⟩ := exists_mem_notMem_of_card_lt_card hl
  simp only [mem_union,not_or] at hn
  exact ⟨t,ht,fun e => hn.1 (e.symm ▸ hu),fun e => hn.2 (e.symm ▸ hv),
    fun e => hn.1 (mem_filter.mpr ⟨ht,e⟩),fun e => hn.2 (mem_filter.mpr ⟨ht,e⟩)⟩

def holes (D : Finset R) (s : R) := univ.filter fun x => x ∉ D ∧ x+s ∉ D

lemma straight (hs : s ∈ S) (hh : (holes D s).card ≤ 1)
    (half : (holes D s).card = 0 ∨ ∀ t ∈ S, t+t ≠ s)
    (x : R) (hx : x ∈ D) (hy : x+s ∈ D) (hz : x+s+s ∈ D) : False := by
  obtain ⟨t,ht,ht1,ht2,ha,hb⟩ := missing h hs x hx hy (.inl hz)
  obtain ⟨u,hu,hu1,hu2,hc,hd⟩ := missing h hs (x+s) hy hz (.inr (by simpa using hx))
  have hm : x+t ∈ holes D s := mem_filter.mpr ⟨mem_univ _,ha,by rwa [add_right_comm]⟩
  have hn : x+s+u ∈ holes D s := mem_filter.mpr ⟨mem_univ _,hc,by rwa [add_right_comm]⟩
  have eq := card_le_one.mp hh _ hm _ hn
  have et : t = s+u := add_left_cancel (by rw [← add_assoc]; exact eq)
  have htu : t ≠ u := by intro e; rw [e] at et; exact nonzero h hs (by linear_combination -et)
  have htu' : t ≠ -u := by
    rcases half with h0|hh'
    · have := card_pos.mpr (show (holes D s).Nonempty from ⟨_,hm⟩); omega
    · intro e; exact hh' t ht (by linear_combination et + e)
  let y := x+s
  have hn1 : y + -s ∈ D := by simpa [y] using hx
  have hn2 : y + s ∈ D := hz
  have nm : y + -t ∉ D := fun v => h.tri y hy (-s) (h.neg _ hs) (-t) (h.neg _ ht)
    hn1 v (by convert hu using 1; linear_combination et)
  have np : y + -u ∉ D := fun v => h.tri y hy s hs (-u) (h.neg _ hu)
    hn2 v (by convert ht using 1; linear_combination -et)
  let F : Finset R := {t,-t,u,-u}
  have fc : F.card = 4 := by
    have ht' := distinct h ht
    have hu' := distinct h hu
    simp [F,ht',hu',htu,htu',neg_eq_iff_eq_neg]
  have sub : F ⊆ S := by
    intro i hi
    simp only [F,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact ht
    · exact h.neg _ ht
    · exact hu
    · exact h.neg _ hu
  have hl : S.filter (fun i => y+i ∈ D) ⊆ S \ F := by
    intro i hi
    obtain ⟨hi,hv⟩ := mem_filter.mp hi
    refine mem_sdiff.mpr ⟨hi,?_⟩
    simp only [F,mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl|rfl)
    · exact hb hv
    · exact nm hv
    · exact hc hv
    · exact np hv
  have := card_le_card hl
  rw [h.deg y hy,card_sdiff_of_subset sub,h.six,fc] at this
  omega
end Middle31
