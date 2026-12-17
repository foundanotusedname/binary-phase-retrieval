import Pilot.PhaseRecovery.TapeKeys

open Finset
namespace PhaseRecovery.Tape.KeyExpr
open Uniform Bits LinearPool
variable {qs : List ℕ}

/-- Serialise and look up a derived difference in the original sorted binary records. -/
def query (w : ℕ) (t : Stream) (a : KeyExpr (Space qs)) : ℕ × ℕ :=
  let v := a.runBits w
  let y := lookupM (coordKey qs) (coordMeter qs) t v.1
  (y.1,v.2+(coordKey qs v.1).length+y.2)

def fetchCap (w k : ℕ) := k*(w*unitCost (w+k))+w*(2*(w+k)+2)+2*w

theorem query_spec (X : Finset (Space qs)) (s : Stream) (hi : Input qs X s)
    (a : KeyExpr (Space qs)) (ha : a.over (supp X)) {k : ℕ} (hk : a.ops ≤ k) :
    let v := query s.length (tape (coordKey qs) (supp X) (C X)) a
    v.1 = C X a.eval ∧ v.1 ≤ s.length ∧ v.2 ≤ fetchCap s.length k := by
  letI : Inhabited (Space qs) := ⟨0⟩
  have hq : qs.length ≤ s.length := by
    obtain ⟨xs,_,rfl⟩ := hi
    rw [List.length_append]
    have := header_count qs
    omega
  have hl : (tape (coordKey qs) (supp X) (C X)).length ≤ s.length := by
    obtain ⟨xs,hp,rfl⟩ := hi
    rw [List.length_append,hp.flatten.length_eq]
    exact Nat.le_add_left _ _
  obtain ⟨ea,sa,ca⟩ := runBits_spec X s hi a ha
  have hd := a.depth_le_ops.trans hk
  have hw := key_span_bound qs a.eval (sa.trans (Nat.add_le_add_left hd _))
  obtain ⟨he,hu⟩ := lookupM_tape (coord_read qs) (coord_meter qs) (supp X) (C X) a.eval
  have ht : (if a.eval ∈ supp X then C X a.eval else 0) = C X a.eval := by
    split
    · rfl
    · next hn => rw [diff_mem_iff] at hn; omega
  dsimp only [query]
  rw [ea,he,ht]
  refine ⟨rfl,(table_entry X _).trans (input_support qs X s hi),?_⟩
  refine Nat.add_le_add (Nat.add_le_add (ca.trans ?_) (hw.trans (Nat.mul_le_mul_right _ hq)))
    (hu.trans (Nat.mul_le_mul_left 2 hl))
  unfold unitCost
  gcongr

/-- A sequence of table queries with an explicit pass over the binary records for each. -/
def batch (w : ℕ) (t : Stream) : List (KeyExpr (Space qs)) → List ℕ × ℕ
  | [] => ([],0)
  | a::as =>
    let u := query w t a
    let v := batch w t as
    (u.1::v.1,u.2 + (natural u.1).length + v.2)

theorem batch_spec (X : Finset (Space qs)) (s : Stream) (hi : Input qs X s)
    (as : List (KeyExpr (Space qs))) {k : ℕ} (ha : ∀ a ∈ as, a.over (supp X) ∧ a.ops ≤ k) :
    let r := batch s.length (tape (coordKey qs) (supp X) (C X)) as
    r.1 = as.map (fun a => C X a.eval) ∧
    r.2 ≤ as.length*(fetchCap s.length k + (2*s.length+1)) := by
  induction as with
  | nil => simp [batch]
  | cons a as ih =>
    obtain ⟨he,hl,hc⟩ := query_spec X s hi a (ha a (by simp)).1 (ha a (by simp)).2
    obtain ⟨ev,cv⟩ := ih (fun b hb => ha b (List.mem_cons_of_mem _ hb))
    simp only [batch,List.map_cons,List.length_cons]
    rw [Nat.succ_mul as.length]
    refine ⟨by rw [he,ev],?_⟩
    rw [Nat.add_comm (as.length*_)]
    refine Nat.add_le_add (Nat.add_le_add hc ?_) cv
    rw [natural_length]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ((Nat.size_le.mpr (Nat.lt_two_pow_self)).trans hl)) _

end PhaseRecovery.Tape.KeyExpr
#print axioms PhaseRecovery.Tape.KeyExpr.query_spec
#print axioms PhaseRecovery.Tape.KeyExpr.batch_spec
