import Pilot.PhaseRecovery.TapeMatrix

open Finset
namespace PhaseRecovery.Tape.KeyExpr
open Uniform Bits LinearPool

/-- Serial access to a vector of self-delimiting counts. The head and every
    skipped field are charged in full, including the final field returned. -/
def readCount : ℕ → Stream → Option (ℕ × ℕ)
  | 0,t => do
    let (n,_,k) ← getNatM t
    return (n,k)
  | i+1,t => do
    let (_,u,k) ← getNatM t
    let (n,l) ← readCount i u
    return (n,k+l)

def counts (xs : List ℕ) : Stream := xs.flatMap natural

theorem counts_length (xs : List ℕ) (w : ℕ) (h : ∀ x ∈ xs, x ≤ w) :
    (counts xs).length ≤ xs.length*(2*w+1) := by
  induction xs with
  | nil => simp [counts]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hl := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hs : x.size ≤ w := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hx
    change (natural x ++ counts xs).length ≤ _
    rw [List.length_append,natural_length,List.length_cons,Nat.succ_mul xs.length]
    omega

theorem readCount_exact (xs : List ℕ) (i n : ℕ) (h : xs[i]? = some n) :
    ∃ k, readCount i (counts xs) = some (n,k) ∧ k ≤ (counts xs).length := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    change ∃ k, readCount i (natural x ++ counts xs) = some (n,k) ∧ k ≤ _
    have hc : counts (x::xs) = natural x ++ counts xs := rfl
    rw [hc,List.length_append]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst n
      rw [readCount,natural_meter x (counts xs)]
      exact ⟨_,rfl,Nat.le_add_right _ _⟩
    | succ i =>
      rw [List.getElem?_cons_succ] at h
      obtain ⟨k,hk,hl⟩ := ih i h
      rw [readCount,natural_meter x (counts xs)]
      refine ⟨(natural x).length+k,?_,Nat.add_le_add_left hl _⟩
      simp [hk]

variable {G : Type} [AddCommGroup G] [DecidableEq G]

def flatCounts (X : Finset G) (rows cols : List G) :=
  rows.flatMap fun x => cols.map fun y => C X (x-y)

theorem flat_at (X : Finset G) (rows cols : List G) {i j : ℕ} {x y : G}
    (hx : rows[i]? = some x) (hy : cols[j]? = some y) :
    (flatCounts X rows cols)[i*cols.length+j]? = some (C X (x-y)) := by
  induction rows generalizing i with
  | nil => simp at hx
  | cons a rows ih =>
    rw [flatCounts,List.flatMap_cons]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hx
      subst a
      have hj : j < cols.length := (List.getElem?_eq_some_iff.mp hy).choose
      rw [Nat.zero_mul,zero_add,List.getElem?_append_left (by rw [List.length_map]; exact hj),List.getElem?_map,hy]
      rfl
    | succ i =>
      rw [List.getElem?_cons_succ] at hx
      rw [Nat.succ_mul,List.getElem?_append_right (by rw [List.length_map]; omega),List.length_map]
      rw [show i*cols.length+cols.length+j-cols.length = i*cols.length+j by omega]
      exact ih hx

theorem flat_bound (X : Finset G) (rows cols : List G) {w : ℕ} (hw : (supp X).card ≤ w) :
    (counts (flatCounts X rows cols)).length ≤ rows.length*cols.length*(2*w+1) := by
  have length (rs : List G) : (flatCounts X rs cols).length = rs.length*cols.length := by
    induction rs with
    | nil => simp [flatCounts]
    | cons a rs ih =>
      change ((cols.map (fun y => C X (a-y))) ++ flatCounts X rs cols).length = _
      rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,add_comm]
  rw [← length rows]
  apply counts_length
  intro z hz
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp hz
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  have hcard : X.card ≤ (supp X).card := by
    by_cases hx : X.Nonempty
    · obtain ⟨x,hx⟩ := hx
      calc
        _ = (X.image (fun z => z-x)).card := (card_image_of_injective _ (by intro a b h; exact sub_left_injective h)).symm
        _ ≤ _ := Finset.card_le_card (by
          intro z hz
          obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
          exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hx]; exact Nat.zero_le _
  exact (Finset.card_filter_le _ _).trans (hcard.trans hw)

def cell (cols i j : ℕ) (t : Stream) := readCount (i*cols+j) t

theorem cell_spec (X : Finset G) (keys : List G) {w i j : ℕ} {x y : G}
    (hw : (supp X).card ≤ w) (hl : keys.length ≤ w)
    (hx : keys[i]? = some x) (hy : keys[j]? = some y) :
    ∃ k, cell keys.length i j (counts (flatCounts X keys keys)) = some (C X (x-y),k) ∧
      k ≤ w^2*(2*w+1) := by
  obtain ⟨k,hk,hc⟩ := readCount_exact _ _ _ (flat_at X keys keys hx hy)
  refine ⟨k,hk,hc.trans ((flat_bound X keys keys hw).trans ?_)⟩
  rw [sq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hl hl)

end PhaseRecovery.Tape.KeyExpr
#print axioms PhaseRecovery.Tape.KeyExpr.counts_length
#print axioms PhaseRecovery.Tape.KeyExpr.readCount_exact
#print axioms PhaseRecovery.Tape.KeyExpr.flat_at
#print axioms PhaseRecovery.Tape.KeyExpr.flat_bound
#print axioms PhaseRecovery.Tape.KeyExpr.cell_spec
