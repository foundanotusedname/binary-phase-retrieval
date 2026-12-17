import Pilot.PhaseRecovery.TapeQueries

open Finset
namespace PhaseRecovery.Tape.KeyExpr
open Uniform Bits LinearPool
variable {qs : List ℕ}

/-- Rows and columns use the same ordered support. -/
def differences {G : Type} (keys : List G) : List (KeyExpr G) :=
  keys.flatMap fun x => keys.map fun y => app true (key x) (key y)

theorem differences_length {G : Type} (keys : List G) :
    (differences keys).length = keys.length^2 := by
  simp [differences,List.length_flatMap,Function.comp_def,sq]

theorem differences_over {G : Type} (keys : List G) (S : Finset G) (hk : ∀ x ∈ keys, x ∈ S)
    (a : KeyExpr G) (ha : a ∈ differences keys) : a.over S ∧ a.ops ≤ 1 := by
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  exact ⟨⟨hk x hx,hk y hy⟩,le_rfl⟩

/-- The flattened matrix includes zero on absent differences and handles repeated entries. -/
theorem differences_image {G : Type} [AddCommGroup G] [DecidableEq G] (keys : List G) (X : Finset G) :
    (differences keys).map (fun a => C X a.eval) =
      keys.flatMap (fun x => keys.map fun y => C X (x-y)) := by
  simp only [differences,List.map_flatMap,List.map_map,Function.comp_def,eval,if_true]

def tableCharge (t : ℕ) := t^2 * (fetchCap t 1 + (2*t+1))

theorem difference_table (X : Finset (Space qs)) (s : Stream) (hi : Input qs X s) :
    let keys := (supp X).sort (· ≤ ·)
    let r := batch s.length (tape (coordKey qs) (supp X) (C X)) (differences keys)
    r.1 = keys.flatMap (fun x => keys.map fun y => C X (x-y)) ∧
    r.1.length = (supp X).card^2 ∧ r.2 ≤ tableCharge s.length := by
  let keys := (supp X).sort (· ≤ ·)
  have hs : ∀ x ∈ keys, x ∈ supp X := fun _ h => (Finset.mem_sort _).mp h
  obtain ⟨hr,hc⟩ := batch_spec X s hi (differences keys) (differences_over keys _ hs)
  have hl : (differences keys).length = (supp X).card^2 := by
    rw [differences_length,Finset.length_sort]
  refine ⟨hr.trans (differences_image keys X),?_,hc.trans ?_⟩
  · rw [hr,List.length_map,hl]
  · rw [hl]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (input_support qs X s hi) 2)

end PhaseRecovery.Tape.KeyExpr
#print axioms PhaseRecovery.Tape.KeyExpr.differences_length
#print axioms PhaseRecovery.Tape.KeyExpr.differences_over
#print axioms PhaseRecovery.Tape.KeyExpr.differences_image
#print axioms PhaseRecovery.Tape.KeyExpr.difference_table
