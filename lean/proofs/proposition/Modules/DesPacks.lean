import DesDirection
namespace Middle31
def packs : ℕ → ℕ → List (List Bool)
  | 0, r => if r = 0 then [[]] else []
  | n+1,r =>
    (packs n r).map (fun l => false::true::true::l) ++
    (if 1 ≤ r then (packs n (r-1)).map (fun l => false::true::l) else []) ++
    (if 2 ≤ r then (packs n (r-2)).map (fun l => false::l) else [])

def Clean (w : List Bool) := ∀ i : ℕ,
  w[i]? = some true → w[i+1]? = some true → w[i+2]? ≠ some true

lemma Clean.tail {x : Bool} {w : List Bool} (h : Clean (x::w)) : Clean w :=
  fun i => by simpa using h (i+1)

def Starts (w : List Bool) := w[0]? ≠ some true
lemma length_bound {w : List Bool} (hw : Clean w) (hs : Starts w) :
    w.length ≤ 3*w.count false := by
  induction n : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    subst n
    cases w with
    | nil => simp
    | cons b w =>
      cases b
      · by_cases h : Starts w
        · have := ih _ (by simp : w.length < _) (w:=w) hw.tail h rfl
          simp; omega
        cases w with
        | nil => simp
        | cons b w =>
          cases b
          · simp [Starts] at h
          by_cases h' : Starts w
          · have := ih _ (by simp : w.length < _) (w:=w) hw.tail.tail h' rfl
            simp; omega
          cases w with
          | nil => simp
          | cons b w =>
            cases b
            · simp [Starts] at h'
            have h'' : Starts w := hw 1 rfl rfl
            have := ih _ (by simp; omega : w.length < _) (w:=w) hw.tail.tail.tail h'' rfl
            simp; omega
      · simp [Starts] at hs

lemma pack {w : List Bool} (hw : Clean w) (hs : Starts w) {k r : ℕ}
    (hk : w.count false = k) (hr : w.length+r = 3*k) : w ∈ packs k r := by
  induction k generalizing w r with
  | zero =>
    have hl : w.length = 0 := by omega
    have : r = 0 := by omega
    simp [List.length_eq_zero_iff.mp hl,this,packs]
  | succ k ih =>
    cases w with
    | nil => simp at hk
    | cons b w =>
      cases b
      · simp at hk hr
        by_cases h : Starts w
        · have := length_bound hw.tail h
          have hr' : 2 ≤ r := by omega
          have hm := ih hw.tail h hk (show w.length+(r-2)=3*k by omega)
          rw [packs,ite_eq_left hr']
          exact List.mem_append_right _ (List.mem_map.mpr ⟨_,hm,rfl⟩)
        cases w with
        | nil => simp [Starts] at h
        | cons b w =>
          cases b
          · simp [Starts] at h
          simp at hk hr
          by_cases h' : Starts w
          · have := length_bound hw.tail.tail h'
            have hr' : 1 ≤ r := by omega
            have hm := ih hw.tail.tail h' hk (show w.length+(r-1)=3*k by omega)
            rw [packs,ite_eq_left hr']
            exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,hm,rfl⟩))
          cases w with
          | nil => simp [Starts] at h'
          | cons b w =>
            cases b
            · simp [Starts] at h'
            simp at hk hr
            have h'' : Starts w := hw 1 rfl rfl
            have hm := ih hw.tail.tail.tail h'' hk (show w.length+r=3*k by omega)
            rw [packs]
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,hm,rfl⟩))
      · simp [Starts] at hs
end Middle31
