import DesWord
import DesTable
namespace Middle31
open Finset
variable {S D : Finset R} (h : Copy S D) {s : R}
include h
lemma twoOthers (hs : s ∈ S) :
    ∃ a b : ℕ, 1 < a ∧ a < b ∧ b < 16 ∧ a*s ∈ S ∧ b*s ∈ S := by
  let T := (Icc 1 15).filter fun i : ℕ => i*s ∈ S
  let P := T.image fun i : ℕ => (i:R)*s
  have sub : S ⊆ P ∪ P.image Neg.neg := by
    intro t ht
    have rep : ∀ u : R, u ≠ 0 → ∃ i : Fin 16, 1 ≤ i.val ∧
        (u = i.val ∨ u = -(i.val:R)) := by decide +kernel
    obtain ⟨i,hi,hu⟩ := rep (t/s) (div_ne_zero (nonzero h ht) (nonzero h hs))
    have hi' : i.val ∈ Icc 1 15 := mem_Icc.mpr ⟨hi,by omega⟩
    rcases hu with e | e
    · have et := (div_eq_iff (nonzero h hs)).mp e
      exact mem_union_left _ (mem_image.mpr ⟨i.val,mem_filter.mpr ⟨hi',et ▸ ht⟩,et.symm⟩)
    · have et := (div_eq_iff (nonzero h hs)).mp e
      rw [neg_mul] at et
      have ht' : (i.val:R)*s ∈ S := by simpa [et] using h.neg t ht
      exact mem_union_right _ (mem_image.mpr ⟨_,mem_image.mpr ⟨i.val,mem_filter.mpr ⟨hi',ht'⟩,rfl⟩,et.symm⟩)
  have ht : 2 ≤ (T.erase 1).card := by
    have hu := (card_le_card sub).trans (card_union_le _ _)
    have hv : P.card ≤ T.card := card_image_le
    have hw : (P.image Neg.neg).card ≤ P.card := card_image_le
    have hg := pred_card_le_card_erase (s:=T) (a:=1)
    rw [h.six] at hu
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp ht
  have info (k : ℕ) (hk : k ∈ T.erase 1) : 1 < k ∧ k < 16 ∧ k*s ∈ S := by
    simp only [T,mem_erase,mem_filter,mem_Icc] at hk
    exact ⟨by omega,by omega,hk.2.2⟩
  have ia := info a ha
  have ib := info b hb
  rcases lt_or_gt_of_ne hab with e|e
  · exact ⟨a,b,ia.1,e,ib.2.1,ia.2.2,ib.2.2⟩
  · exact ⟨b,a,ib.1,e,ia.2.1,ib.2.2,ia.2.2⟩

lemma wordGood (hs : s ∈ S) (hh : (holes D s).card ≤ 1)
    (half : (holes D s).card = 0 ∨ ∀ t ∈ S, t+t ≠ s)
    (x : R) (hx : x ∉ D) (hy : x+s ∉ D ∨ x+s+s ∉ D) :
    seq31 D x s ∈ candidates := by
  have h0 : Starts (seq31 D x s) := by
    intro e
    exact hx (by simpa using active e)
  have hc : Clean (seq31 D x s) := by
    intro i h1 h2 h3
    apply straight h hs hh half _ (active h1)
    · simpa [add_mul,add_assoc] using active h2
    · simpa [add_mul,two_mul,add_assoc] using active h3
  refine List.mem_filter.mpr ⟨pack hc h0 (count31 h x s (nonzero h hs)) (by simp [seq31]),?_⟩
  rw [entry (by decide : 1 < 31),entry (by decide : 2 < 31)]
  simpa [two_mul,add_assoc] using hy
end Middle31
