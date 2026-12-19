import Std

namespace WinningLayer

abbrev Mon := List Nat
abbrev Terms := List Mon

def picks : Mon → Terms
  | [] => [[]]
  | i :: L => picks L ++ (picks L).map (List.cons i)

def trunc (D : Nat) (L : Mon) : Terms := (picks L).filter (fun t => decide (t.length ≤ D))

def keep (p : Nat → Bool) (L : Terms) : Terms := L.filter (fun t => t.all p)

def err (p : Nat → Bool) (L : Terms) : Terms := L.filter (fun t => !(t.all p))

theorem head_filter (i : Nat) (p : Nat → Bool) (L : Terms) :
    keep p (L.map (List.cons i)) = if p i then (keep p L).map (List.cons i) else [] := by
  induction L with
  | nil => simp [keep]
  | cons t L ih =>
    cases hi : p i <;> cases ht : t.all p <;> simp [keep,hi,ht] at ih ⊢ <;> simp [ih]

theorem keep_picks (p : Nat → Bool) (L : Mon) :
    keep p (picks L) = picks (L.filter p) := by
  induction L with
  | nil => simp [keep,picks]
  | cons i L ih =>
    rw [picks,keep,List.filter_append]
    change keep p (picks L) ++ keep p ((picks L).map (List.cons i)) = _
    rw [head_filter,ih]
    cases h : p i <;> simp [h,picks]

theorem picked (L t : Mon) (ht : t ∈ picks L) : t.length ≤ L.length ∧ ∀ i ∈ t, i ∈ L := by
  induction L generalizing t with
  | nil => simp [picks] at ht; subst t; simp
  | cons a L ih =>
    rw [picks,List.mem_append,List.mem_map] at ht
    rcases ht with h|⟨v,h,rfl⟩
    · obtain ⟨hlen,hm⟩ := ih t h
      exact ⟨by simp; omega,fun i hi => List.mem_cons_of_mem _ (hm i hi)⟩
    · obtain ⟨hlen,hm⟩ := ih v h
      refine ⟨by simpa using hlen,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hv
      · simp
      · exact List.mem_cons_of_mem _ (hm i hv)

theorem commute (D : Nat) (p : Nat → Bool) (L : Terms) :
    keep p (L.filter fun t => decide (t.length ≤ D)) =
      (keep p L).filter (fun t => decide (t.length ≤ D)) := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    cases ht : t.all p <;> by_cases h : t.length ≤ D <;>
      simp [keep,ht,h] at ih ⊢ <;> simp [ih]

/-- List equality retains all multiplicities, independently of the coefficient ring. -/
theorem local_product (D : Nat) (p : Nat → Bool) (L : Mon) (bound : (L.filter p).length ≤ D) :
    keep p (trunc D L) = picks (L.filter p) := by
  rw [trunc,commute,keep_picks]
  apply List.filter_eq_self.mpr
  intro t ht
  exact decide_eq_true (Nat.le_trans (picked _ t ht).1 bound)

theorem outside (p : Nat → Bool) (t : Mon) (h : t.all p = false) :
    ∃ i ∈ t, p i = false := by
  induction t with
  | nil => simp at h
  | cons i t ih =>
    cases hi : p i
    · exact ⟨i,by simp,hi⟩
    · obtain ⟨j,hj,hp⟩ := ih (by simpa [hi] using h)
      exact ⟨j,List.mem_cons_of_mem _ hj,hp⟩

def near (H cost : Nat → Int) (s : Int) (i : Nat) := decide (s-1 ≤ H i - cost i)

theorem winner (H cost : Nat → Int) (s : Int) (i : Nat) (pos : 1 ≤ cost i)
    (win : H i - cost i = s) : s < H i ∧ near H cost s i = true ∧ cost i ≤ H i - s := by
  simp [near]; omega

theorem outside_witness (D : Nat) (H cost : Nat → Int) (s : Int) (L t : Mon)
    (active : ∀ i ∈ L, s < H i) (h : t ∈ err (near H cost s) (trunc D L)) :
    t.length ≤ D ∧ ∃ i ∈ t, i ∈ L ∧ s < H i ∧ H i - s + 2 ≤ cost i := by
  obtain ⟨ht,hb⟩ := List.mem_filter.mp h
  obtain ⟨hm,hd⟩ := List.mem_filter.mp ht
  obtain ⟨i,hi,ho⟩ := outside (near H cost s) t (by simpa using hb)
  have hx := (picked L t hm).2 i hi
  refine ⟨of_decide_eq_true hd,i,hi,hx,active i hx,?_⟩
  simp [near] at ho
  omega

def mono (b : Nat → Int) : Mon → Int
  | [] => 1
  | i::t => (-b i) * mono b t

def evalT (b : Nat → Int) (L : Terms) : Int := (L.map (mono b)).sum

def full (b : Nat → Int) : Mon → Int
  | [] => 1
  | i :: L => (1-b i) * full b L

theorem append_eval (b : Nat → Int) (L M : Terms) :
    evalT b (L ++ M) = evalT b L + evalT b M := by
  induction L with
  | nil => simp [evalT]
  | cons t L ih =>
    simp only [evalT,List.cons_append,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem prefix_eval (b : Nat → Int) (i : Nat) (L : Terms) :
    evalT b (L.map (List.cons i)) = (-b i)*evalT b L := by
  induction L with
  | nil => simp [evalT]
  | cons t L ih =>
    simp only [evalT,List.map_cons,List.sum_cons,mono,Int.mul_add] at ih ⊢
    rw [ih]

theorem expansion (b : Nat → Int) (L : Mon) : evalT b (picks L) = full b L := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [picks,append_eval,prefix_eval,ih,full,Int.sub_mul,Int.one_mul,Int.neg_mul]
    omega

theorem parts (p : Nat → Bool) (b : Nat → Int) (L : Terms) :
    evalT b L = evalT b (keep p L) + evalT b (err p L) := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    cases ht : t.all p <;> simp [keep,err,evalT,ht] at ih ⊢ <;> omega

theorem winning_split (D : Nat) (p : Nat → Bool) (L : Mon) (b : Nat → Int)
    (bound : (L.filter p).length ≤ D) :
    evalT b (trunc D L) = full b (L.filter p) + evalT b (err p (trunc D L)) := by
  rw [parts p b (trunc D L),local_product D p L bound,expansion]

#print axioms head_filter
#print axioms keep_picks
#print axioms picked
#print axioms commute
#print axioms local_product
#print axioms outside
#print axioms winner
#print axioms outside_witness
#print axioms append_eval
#print axioms prefix_eval
#print axioms expansion
#print axioms parts
#print axioms winning_split
end WinningLayer
