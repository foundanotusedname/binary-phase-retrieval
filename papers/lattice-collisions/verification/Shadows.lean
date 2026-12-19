import Std

namespace Shadows
abbrev Term := List Nat
abbrev Column := Nat → Bool

def subsets : Term → List Term
  | [] => [[]]
  | i :: t => subsets t ++ (subsets t).map (List.cons i)

def localTerms (p : Column) (L : List Term) := L.filter fun t => t.all p

def shadow (F : List Column) (t : Term) := t.isEmpty || F.any (fun p => t.all p)

def retain (F : List Column) (L : List Term) := L.filter (shadow F)

theorem keep (p : Column) (F : List Column) (hp : p ∈ F) (t : Term) (ht : t.all p = true) :
    shadow F t = true := by
  have h : F.any (fun q => t.all q) = true := List.any_eq_true.mpr ⟨p,hp,ht⟩
  simp [shadow,h]

theorem exactLocal (p : Column) (F : List Column) (hp : p ∈ F) (L : List Term) :
    localTerms p (retain F L) = localTerms p L := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    unfold localTerms retain at *
    cases ht : t.all p with
    | true => simp [List.filter,ht,keep p F hp t ht,ih]
    | false => cases hs : shadow F t <;> simp [List.filter,hs,ht,ih]

theorem split (p : Column) (i : Nat) (L : List Term) :
    localTerms p (L.map (List.cons i)) = if p i then (localTerms p L).map (List.cons i) else [] := by
  induction L with
  | nil => simp [localTerms]
  | cons t L ih =>
    cases hi : p i <;> cases ht : t.all p <;> simp [localTerms,hi,ht] at ih ⊢ <;> simp [ih]

theorem localSubsets (p : Column) (I : Term) :
    localTerms p (subsets I) = subsets (I.filter p) := by
  induction I with
  | nil => simp [localTerms,subsets]
  | cons i I ih =>
    rw [subsets,localTerms,List.filter_append]
    change localTerms p (subsets I) ++ localTerms p ((subsets I).map (List.cons i)) = _
    rw [split,ih]
    cases hi : p i <;> simp [hi,subsets]

theorem complete (p : Column) (F : List Column) (hp : p ∈ F) (I : Term) :
    localTerms p (retain F (subsets I)) = subsets (I.filter p) := by
  rw [exactLocal p F hp,localSubsets]

theorem size (I : Term) : (subsets I).length = 2 ^ I.length := by
  induction I with
  | nil => rfl
  | cons i I ih => simp [subsets,ih,Nat.pow_succ,Nat.mul_two]

theorem outside (p : Column) (t : Term) (ht : t.all p = false) :
    ∃ i ∈ t, p i = false := by
  induction t with
  | nil => simp at ht
  | cons i t ih =>
    cases hi : p i with
    | false => exact ⟨i,by simp,hi⟩
    | true =>
      obtain ⟨j,hj,hf⟩ := ih (by simpa [hi] using ht)
      exact ⟨j,List.mem_cons_of_mem i hj,hf⟩

theorem addColumn (p : Column) (F : List Column) (L : List Term) :
    (retain (p :: F) L).length ≤ (retain F L).length + (localTerms p L).length := by
  induction L with
  | nil => simp [retain]
  | cons t L ih =>
    have h : shadow (p :: F) t = (shadow F t || t.all p) := by
      simp [shadow,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]
    unfold retain localTerms at *
    cases hs : shadow F t <;> cases ht : t.all p <;> simp [List.filter,h,hs,ht] <;> omega

theorem emptyColumn (I : Term) : (retain [] (subsets I)).length = 1 := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    have h (L : List Term) : retain [] (L.map (List.cons i)) = [] := by
      induction L with
      | nil => rfl
      | cons t L e => simp [retain,shadow] at e ⊢
    rw [subsets,retain,List.filter_append]
    change (retain [] (subsets I) ++ retain [] ((subsets I).map (List.cons i))).length = 1
    rw [h,List.append_nil,ih]

theorem budget (I : Term) (F : List Column) (K : Nat)
    (h : ∀ p ∈ F, 2 ^ (I.filter p).length ≤ K) :
    (retain F (subsets I)).length ≤ 1 + F.length * K := by
  induction F with
  | nil => simp [emptyColumn]
  | cons p F ih =>
    have a := addColumn p F (subsets I)
    rw [localSubsets,size] at a
    have b := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    have c := h p (by simp)
    rw [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

#print axioms keep
#print axioms exactLocal
#print axioms split
#print axioms localSubsets
#print axioms complete
#print axioms size
#print axioms outside
#print axioms addColumn
#print axioms emptyColumn
#print axioms budget
end Shadows
