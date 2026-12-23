import DesPacks
namespace Middle31
open Finset
instance : Fact (Nat.Prime 31) := ⟨by decide⟩
variable {S D : Finset R} (h : Copy S D)
include h
lemma omitted : Dᶜ.card = 11 := by rw [card_compl,h.twenty,ZMod.card]
lemma origin (s : R) : ∃ x : R, x ∉ D ∧ (x+s ∉ D ∨ x+s+s ∉ D) := by
  by_contra! hn
  let f : R × Bool → R := fun p => if p.2 then p.1+s else p.1+s+s
  by_cases hs : s = 0
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Dᶜ.card by rw [omitted h];decide)
    exact (mem_compl.mp hx) (by simpa [hs] using (hn x (mem_compl.mp hx)).1)
  have hl : (Dᶜ ×ˢ (univ : Finset Bool)).card ≤ D.card := by
    apply card_le_card_of_injOn f
    · rintro ⟨x,b⟩ hx
      have hm := hn x (mem_compl.mp (mem_product.mp hx).1)
      cases b
      · exact hm.2
      · exact hm.1
    · rintro ⟨x,b⟩ hx ⟨y,c⟩ hy he
      have h1 := mem_compl.mp (mem_product.mp hx).1
      have h2 := mem_compl.mp (mem_product.mp hy).1
      cases b <;> cases c <;> simp [f] at he ⊢
      · exact he
      · exact (h2 (he ▸ (hn x h1).1)).elim
      · exact (h1 (he.symm ▸ (hn y h2).1)).elim
      · exact he
  simp [omitted h,h.twenty] at hl

def seq31 (D : Finset R) (x s : R) : List Bool :=
  (List.range 31).map fun i : ℕ => decide (x+i*s ∈ D)
omit h in
lemma entry {x s : R} {i : ℕ} (hi : i < 31) :
    (seq31 D x s)[i]? = some (decide (x+i*s ∈ D)) := by
  simp [seq31,hi]
omit h in
lemma active {x s : R} {i : ℕ} (hi : (seq31 D x s)[i]? = some true) :
    x+i*s ∈ D := by
  have hl := List.getElem?_eq_some_iff.mp hi
  have hn : i < 31 := by simpa [seq31] using hl.choose
  rwa [entry hn,Option.some.injEq,decide_eq_true_eq] at hi

lemma count31 (x s : R) (hs : s ≠ 0) : (seq31 D x s).count false = 11 := by
  let p := fun i : ℕ => x+i*s ∉ D
  have hc : (seq31 D x s).count false = (range 31 |>.filter p).card := by
    rw [← Nat.count_eq_card_filter_range]
    simp [seq31,List.count,List.countP_map,Nat.count,Function.comp_def]
  rw [hc,← omitted h]
  apply card_bij' (fun (i : ℕ) _ => x+i*s) (fun y _ => ((y-x)/s).val)
  · exact fun i hi => mem_compl.mpr (mem_filter.mp hi).2
  · intro y hy
    refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),?_⟩
    simpa [p,div_mul_cancel₀ _ hs] using (mem_compl.mp hy)
  · intro i hi
    simp [mul_div_cancel_right₀ _ hs,ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hi).1)]
  · intro y hy
    simp [div_mul_cancel₀ _ hs]
end Middle31
