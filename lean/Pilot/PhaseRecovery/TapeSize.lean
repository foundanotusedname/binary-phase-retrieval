import Pilot.PhaseRecovery.TapeLookup

open Finset
namespace PhaseRecovery.Tape
open Uniform Encoding

variable {G : Type} {put : G → Stream} {get : Reader G}

theorem key_count [DecidableEq G] [Inhabited G] (h : Parses put get) (S : Finset G) (T : G → ℕ) :
    S.card ≤ (tape put S T).length := by
  have hh := List.toFinset_card_le ((load get (tape put S T)).map Prod.fst)
  rw [load_keys h,List.length_map] at hh
  exact hh.trans ((count_le_length put _).trans_eq (congrArg List.length (dump_load h S T)))

theorem size_sum [DecidableEq G] (put : G → Stream) (xs : List (G × ℕ))
    (f : G → ℕ) (hf : ∀ x, f x ≤ (put x).length+1) :
    (∑ x ∈ (xs.map Prod.fst).toFinset, f x) ≤ (dump put xs).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change _ ≤ (row put x ++ dump put xs).length
    rw [List.map_cons,List.toFinset_cons,List.length_append,row_length]
    have ha := hf x.1
    by_cases h : x.1 ∈ (xs.map Prod.fst).toFinset
    · rw [Finset.insert_eq_of_mem h];omega
    · rw [sum_insert h];omega

theorem size_input [DecidableEq G] [Inhabited G] (h : Parses put get) (S : Finset G) (T : G → ℕ)
    (f : G → ℕ) (hf : ∀ x, f x ≤ (put x).length+1) :
    (∑ x ∈ S, f x) ≤ (tape put S T).length := by
  have hh := size_sum put (load get (tape put S T)) f hf
  rw [load_keys h,dump_load h] at hh
  exact hh

theorem grid_input {d : ℕ} (S : Finset (Fin d → ℤ)) (T : (Fin d → ℤ) → ℕ) :
    latticeLength S ≤ (tape vectorKey S T).length+1 := by
  unfold latticeLength
  rw [Nat.add_comm]
  exact Nat.add_le_add_right (size_input (put := vectorKey) (get := getVector d)
    getVector_append S T _ (fun x => by rw [vector_length];omega)) _

theorem line_input (S : Finset ℤ) (T : ℤ → ℕ) : lineLength S ≤ (tape integer S T).length+1 := by
  unfold lineLength
  rw [Nat.add_comm]
  exact Nat.add_le_add_right (size_input (put := integer) (get := getInt)
    getInt_append S T _ (fun x => by rw [integer_length];omega)) _

end PhaseRecovery.Tape
#print axioms PhaseRecovery.Tape.grid_input
#print axioms PhaseRecovery.Tape.line_input
