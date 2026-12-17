import Pilot.PhaseRecovery.TapeSize
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Lex

namespace PhaseRecovery.Tape
open Uniform Finset

/-- Sorting is implemented by insertion into the sorted suffix. Each comparison
    reserves a scan of the two rows including an end marker. -/
def place (x : Stream) : List Stream → List Stream × ℕ
  | [] => ([x],1)
  | y::ys =>
    let k := x.length + y.length + 1
    if x ≤ y then (x::y::ys,k) else
      let r := place x ys
      (y::r.1,k+r.2)

def orderRows : List Stream → List Stream × ℕ
  | [] => ([],0)
  | x::xs =>
    let t := orderRows xs
    let r := place x t.1
    (r.1,t.2+r.2)

theorem place_spec (x : Stream) (ys : List Stream) :
    (place x ys).1 = List.orderedInsert (· ≤ ·) x ys ∧
    (place x ys).2 ≤ ys.length*(x.length+1) + ys.flatten.length + 1 := by
  induction ys with
  | nil => simp [place,List.orderedInsert]
  | cons y ys ih =>
    rw [place,List.orderedInsert,List.length_cons,List.flatten_cons,List.length_append]
    by_cases he : x ≤ y
    · simp only [if_pos he,Nat.succ_mul,true_and];omega
    · simp only [if_neg he,ih.1,Nat.succ_mul,true_and];omega

theorem orderRows_eq (xs : List Stream) : (orderRows xs).1 = xs.insertionSort (· ≤ ·) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [orderRows,List.insertionSort];dsimp only;rw [(place_spec _ _).1,ih]

theorem orderRows_perm (xs : List Stream) : (orderRows xs).1.Perm xs := by
  rw [orderRows_eq];exact List.perm_insertionSort _ _

theorem orderRows_cost (xs : List Stream) :
    (orderRows xs).2 ≤ xs.length*(2*xs.flatten.length+xs.length+1) := by
  induction xs with
  | nil => simp [orderRows]
  | cons x xs ih =>
    have hp := orderRows_perm xs
    have ht := (place_spec x (orderRows xs).1).2
    rw [hp.length_eq,hp.flatten.length_eq] at ht
    rw [orderRows,List.length_cons,List.flatten_cons,List.length_append]
    dsimp only
    nlinarith

theorem orderRows_sorted (xs : List Stream) : (orderRows xs).1.Sorted (· ≤ ·) := by
  rw [orderRows_eq];exact List.sorted_insertionSort _ _

variable {G : Type} [DecidableEq G]

theorem orderRows_records (put : G → Stream) (S : Finset G) (T : G → ℕ) (xs : List Stream)
    (h : xs.Perm (records put S T)) :
    (orderRows xs).1 = records put S T ∧
    (orderRows xs).2 ≤ (tape put S T).length*(3*(tape put S T).length+1) := by
  have he : (orderRows xs).1 = records put S T := List.eq_of_perm_of_sorted ((orderRows_perm xs).trans h) (orderRows_sorted xs) (Finset.sort_sorted _ _)
  have ht := orderRows_cost xs
  have hf : xs.flatten.length = (tape put S T).length := h.flatten.length_eq
  have hc : xs.length ≤ (tape put S T).length := by
    rw [h.length_eq,tape,List.length_flatten]
    have hh : ∀ y ∈ records put S T, 1 ≤ y.length := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := (record_iff put S T y).mp hy
      rw [row_length];omega
    generalize records put S T = ys at hh ⊢
    clear he h hf
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have hu := hh y (by simp)
      have hv := ih (fun z hz => hh z (List.mem_cons_of_mem _ hz))
      rw [List.map_cons,List.sum_cons,List.length_cons];omega
  rw [hf] at ht
  exact ⟨he,ht.trans (Nat.mul_le_mul hc (by omega))⟩

end PhaseRecovery.Tape
#print axioms PhaseRecovery.Tape.orderRows_records
