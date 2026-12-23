import DesStraight
namespace Middle31
open Finset
variable {S D : Finset R} (h : Copy S D)
include h

lemma holeCount : ∑ s ∈ S, (holes D s).card = 6 := by
  classical
  have each (s : R) : (holes D s).card + 9 = (D.filter fun x => x+s ∈ D).card := by
    let T := univ.filter fun x : R => x+s ∈ D
    have ht : T.card = 20 := by
      rw [← h.twenty]
      exact card_bij' (fun x _ => x+s) (fun y _ => y-s)
        (fun x hx => (mem_filter.mp hx).2)
        (fun y hy => mem_filter.mpr ⟨mem_univ _,by simpa using hy⟩)
        (fun x _ => by simp) (fun y _ => by simp)
    have he : holes D s = univ \ (D ∪ T) := by ext; simp [holes,T]
    have hf : (D.filter fun x => x+s ∈ D) = D ∩ T := by ext; simp [T]
    have hc := card_union_add_card_inter D T
    rw [he,hf,card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card]
    have hu := card_le_univ (D ∪ T)
    rw [ZMod.card] at hu
    have := h.twenty
    omega
  have eq : ∑ s ∈ S, ((holes D s).card + 9) = 60 := by
    have count (U : Finset R) (p : R → Prop) [DecidablePred p] :
        (U.filter p).card = ∑ x ∈ U, if p x then 1 else 0 := by simp
    simp_rw [each,count]
    rw [sum_comm]
    simp_rw [← count]
    rw [sum_congr rfl h.deg]
    simp [h.twenty]
  rw [sum_add_distrib] at eq
  simp [h.six] at eq
  omega

lemma select : ∃ s ∈ S, (holes D s).card ≤ 1 ∧
    ((holes D s).card = 0 ∨ ∀ t ∈ S, t+t ≠ s) := by
  by_cases he : ∃ s ∈ S, (holes D s).card = 0
  · obtain ⟨s,hs,he⟩ := he
    exact ⟨s,hs,by omega,.inl he⟩
  push Not at he
  have small (s : R) (hs : s ∈ S) : (holes D s).card ≤ 1 := by
    by_contra! hl
    have hh : ∑ _s ∈ S, (1:ℕ) < ∑ s ∈ S, (holes D s).card :=
      sum_lt_sum (fun t ht => Nat.one_le_iff_ne_zero.mpr (he t ht)) ⟨s,hs,hl⟩
    simp [h.six,holeCount h] at hh
  by_contra! hn
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by rw [h.six]; decide)
  obtain ⟨y,hy,ey⟩ := (hn x hx (small x hx)).2
  obtain ⟨z,hz,ez⟩ := (hn y hy (small y hy)).2
  obtain ⟨w,hw,ew⟩ := (hn z hz (small z hz)).2
  let F : Finset R := {x,-x,y,-y,z,-z,w}
  have hc : F.card = 7 := by
    dsimp [F]
    rw [← ey,← ez,← ew]
    exact (show ∀ a : R, a ≠ 0 →
      ({a+a+(a+a)+(a+a+(a+a)),-(a+a+(a+a)+(a+a+(a+a))),a+a+(a+a),-(a+a+(a+a)),a+a,-(a+a),a} : Finset R).card = 7 by decide +kernel) w (nonzero h hw)
  have sub : F ⊆ S := by
    intro i hi
    simp only [F,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | apply h.neg; assumption
  have := card_le_card sub
  rw [hc,h.six] at this
  omega
end Middle31
