import DesShape
namespace Middle31
open Finset
variable {S D : Finset R} (h : Copy S D) {s : R}

lemma readBit (x s y : R) : bit (seq31 D x s) y = true ↔ x+y*s ∈ D := by
  unfold bit
  rw [entry (ZMod.val_lt y)]
  simp

include h
lemma fits (hs : s ∈ S) (a b : ℕ) (ha : 1 < a) (hab : a < b) (hb : b < 16)
    (hta : (a:R)*s ∈ S) (htb : (b:R)*s ∈ S) (x y : R) :
    validAt (seq31 D x s) a b y = true := by
  let L := dirs a b
  let T := L.filter (fun t => bit (seq31 D x s) (y+t))
  let z := x+y*s
  let f := fun t : R => t*s
  have fi : Function.Injective f := fun _ _ e => mul_right_cancel₀ (nonzero h hs) e
  have distincts : ∀ i j : Fin 16, 1 < i.val → i.val < j.val →
      (dirs i.val j.val).Nodup := by decide +kernel
  have nl : L.Nodup := distincts ⟨a,by omega⟩ ⟨b,hb⟩ ha hab
  have mem (t : R) (ht : t ∈ L) : f t ∈ S := by
    simp only [L,dirs,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [f,hs,hta,htb,h.neg _ hs,h.neg _ hta,h.neg _ htb]
  have cover : (L.map f).toFinset = S := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro t ht
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
      exact mem u hu
    · rw [List.toFinset_card_of_nodup (nl.map fi),List.length_map,h.six]
      exact le_rfl
  have mt (i : R) : i ∈ T ↔ i ∈ L ∧ z+f i ∈ D := by
    simp [T,readBit,z,f,add_mul,add_assoc]
  have ft : (T.map f).toFinset = S.filter (fun t => z+t ∈ D) := by
    ext t
    rw [mem_filter,← cover,List.mem_toFinset,List.mem_toFinset,List.mem_map,List.mem_map]
    simp_rw [mt]
    grind
  by_cases hz : z ∈ D
  · have ht : T.length = 3 := by
      rw [← List.length_map (f:=f),← List.toFinset_card_of_nodup ((nl.filter _).map fi),ft,h.deg _ hz]
    change (!bit (seq31 D x s) y || (T.length == 3 && T.all _)) = true
    rw [Bool.or_eq_true]
    right
    rw [Bool.and_eq_true]
    refine ⟨by simp [ht],List.all_eq_true.mpr ?_⟩
    intro t h1
    apply List.all_eq_true.mpr
    intro u h2
    obtain ⟨htl,hzt⟩ := (mt t).mp h1
    obtain ⟨hul,hzu⟩ := (mt u).mp h2
    have ne : t-u ∉ L := by
      intro e
      apply h.tri z hz (f t) (mem _ htl) (f u) (mem _ hul) hzt hzu
      simpa [f,sub_mul] using mem _ e
    by_cases et : t = u
    · simp [et]
    by_cases eu : t = -u
    · change t-u ∉ dirs a b at ne
      rw [eu] at ne ⊢
      simp [ne]
    have hn : f t ≠ -f u := fun e => eu (fi (by simpa [f] using e))
    have he := h.sq z hz (f t) (mem _ htl) (f u) (mem _ hul) (fi.ne et) hn hzt hzu
    have hf : x+(y+t+u)*s ∉ D := by simpa [z,f,add_mul,add_assoc] using he
    change t-u ∉ dirs a b at ne
    have hoff : bit (seq31 D x s) (y+t+u) ≠ true := fun e => hf ((readBit _ _ _).mp e)
    simp [ne,hoff]
  · have : bit (seq31 D x s) y ≠ true := fun e => hz ((readBit _ _ _).mp e)
    simp [validAt,this]
lemma impossible : False := by
  obtain ⟨s,hs,hh,he⟩ := select h
  obtain ⟨x,hx,hy⟩ := origin h s
  obtain ⟨a,b,ha,hab,hb,hta,htb⟩ := twoOthers h hs
  exact exclude _ (wordGood h hs hh he x hx hy) a b ha hab hb (fits h hs a b ha hab hb hta htb x)
end Middle31
