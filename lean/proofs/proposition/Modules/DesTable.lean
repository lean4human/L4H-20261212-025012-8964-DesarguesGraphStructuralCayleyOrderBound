import DesPacks
namespace Middle31
def dirs (a b : R) : List R := [1,-1,a,-a,b,-b]
def bit (w : List Bool) (x : R) := w[x.val]?.getD false
def validAt (w : List Bool) (a b x : R) : Bool :=
  let L := dirs a b
  let T := L.filter (fun t => bit w (x+t))
  !bit w x || (T.length == 3 &&
    T.all fun t => T.all fun u =>
      t == u || (!L.contains (t-u) && (t == -u || !bit w (x+t+u))))
def sample : List R := [1,2,3,5,8,6,9,29]
def candidates := (packs 11 2).filter fun w =>
  w[1]? == some false || w[2]? == some false
def rowOK (w : List Bool) :=
  (List.range 16).all fun a => (List.range 16).all fun b =>
    !(1 < a && a < b) || !(sample.all (validAt w a b))

lemma table : candidates.all rowOK = true := by decide +kernel

lemma exclude (w : List Bool) (hw : w ∈ candidates) (a b : ℕ) (ha : 1 < a)
    (hab : a < b) (hb : b < 16) (hv : ∀ x, validAt w a b x = true) : False := by
  have hh := List.all_eq_true.mp table w hw
  unfold rowOK at hh
  have he := List.all_eq_true.mp (List.all_eq_true.mp hh a (List.mem_range.mpr (by omega)))
    b (List.mem_range.mpr hb)
  have hgood : sample.all (validAt w a b) = true := List.all_eq_true.mpr (fun i _ => hv i)
  simp [ha,hab,hgood] at he
end Middle31
