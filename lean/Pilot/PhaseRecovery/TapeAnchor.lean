import Pilot.PhaseRecovery.TapeFlags

open Finset
namespace PhaseRecovery.Tape.KeyExpr
open Uniform Bits LinearPool

/-- Derive the support size from the stream and apply the two-column test. -/
def poolInput (j l : ℕ) (s : Stream) : Option (Stream × ℕ) := do
  let ⟨qs,t,h⟩ ← parseHead s
  let u := splitRows (coordMeter qs) t
  let w := u.1.length
  let (m,k) ← matrixInput s
  let v := counts m
  let (bs,z) ← flags w j l v (List.range w)
  return (bs,h+u.2+k+v.length+z)

def poolCap (t : ℕ) := t+2*t+matrixCap t+t^2*(2*t+1)+t*bitCap t

theorem rows_count (qs : List ℕ) (X : Finset (Space qs)) (xs : List Stream)
    (h : xs.Perm (records (coordKey qs) (supp X) (C X))) : xs.length = (supp X).card := by
  rw [h.length_eq,records,Finset.length_sort]
  apply Finset.card_image_of_injOn
  intro x _ y _ hxy
  have hh : (x,C X x) = (y,C X y) := injective_key (parse_row (coord_read qs)) hxy
  exact (Prod.mk.inj hh).1

theorem poolInput_spec (qs : List ℕ) (X : Finset (Space qs)) (s : Stream) (hi : Input qs X s)
    {j l : ℕ} {q r : Space qs} (hq : ((supp X).sort (· ≤ ·))[j]? = some q)
    (hr : ((supp X).sort (· ≤ ·))[l]? = some r) :
    ∃ k, poolInput j l s = some (selectMask ((supp X).sort (· ≤ ·)) (candidatePool (supp X) q r),k) ∧
      k ≤ poolCap s.length := by
  let keys := (supp X).sort (· ≤ ·)
  have hl : keys.length = (supp X).card := by simp [keys]
  have hs := input_support qs X s hi
  obtain ⟨k,hk,hc⟩ := matrixInput_spec qs X s hi
  obtain ⟨z,hz,cz⟩ := pool_bits X keys hs (hl.le.trans hs)
    (fun _ h => (Finset.mem_sort _).mp h) hq hr
  have hv := flat_bound X keys keys hs
  have hv' : (counts (flatCounts X keys keys)).length ≤ s.length^2*(2*s.length+1) := by
    refine hv.trans (Nat.mul_le_mul_right _ ?_)
    rw [hl,sq]
    exact Nat.mul_le_mul hs hs
  obtain ⟨xs,hp,rfl⟩ := hi
  have hn := (rows_count qs X xs hp).trans hl.symm
  have hu := splitRows_exact (coord_meter qs) _ _ xs hp
  change matrixInput (header qs ++ xs.flatten) = some (flatCounts X keys keys,k) at hk
  rw [poolInput,parseHead_spec]
  simp only [Option.bind_eq_bind,Option.bind,hu,hn,hk,hz]
  refine ⟨_,rfl,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) hc) hv') cz⟩
  · rw [List.length_append];exact Nat.le_add_right _ _
  · rw [List.length_append];exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

end PhaseRecovery.Tape.KeyExpr
#print axioms PhaseRecovery.Tape.KeyExpr.rows_count
#print axioms PhaseRecovery.Tape.KeyExpr.poolInput_spec
