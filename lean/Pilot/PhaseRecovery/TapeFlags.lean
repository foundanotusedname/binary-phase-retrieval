import Pilot.PhaseRecovery.TapeCells

open Finset
namespace PhaseRecovery.Tape.KeyExpr
open Uniform Bits LinearPool

/-- Positive entries in two columns identify the pool. -/
def anchorBit (w i j l : ℕ) (t : Stream) : Option (Bool × ℕ) := do
  let (a,u) ← cell w i j t
  let (b,v) ← cell w i l t
  return (decide (0 < a ∧ 0 < b),u+v+1)

def flags (w j l : ℕ) (t : Stream) : List ℕ → Option (Stream × ℕ)
  | [] => some ([],0)
  | i::is => do
    let (b,k) ← anchorBit w i j l t
    let (bs,h) ← flags w j l t is
    return (b::bs,k+h)

variable {G : Type} [AddCommGroup G] [DecidableEq G]

def bitCap (t : ℕ) := t^2*(2*t+1)+t^2*(2*t+1)+1

theorem anchorBit_spec (X : Finset G) (keys : List G) {w i j l : ℕ} {x q r : G}
    (hw : (supp X).card ≤ w) (hl : keys.length ≤ w) (hs : x ∈ supp X)
    (hx : keys[i]? = some x) (hq : keys[j]? = some q) (hr : keys[l]? = some r) :
    ∃ k, anchorBit keys.length i j l (counts (flatCounts X keys keys)) =
      some (decide (x ∈ candidatePool (supp X) q r),k) ∧ k ≤ bitCap w := by
  obtain ⟨u,hu,cu⟩ := cell_spec X keys hw hl hx hq
  obtain ⟨v,hv,cv⟩ := cell_spec X keys hw hl hx hr
  have h : x ∈ candidatePool (supp X) q r ↔ 0 < C X (x-q) ∧ 0 < C X (x-r) := by
    simp only [candidatePool,mem_filter,hs,true_and,diff_mem_iff]
  refine ⟨u+v+1,?_,Nat.add_le_add_right (Nat.add_le_add cu cv) _⟩
  simp [anchorBit,hu,hv,h]

theorem flags_spec (X : Finset G) (keys : List G) {w j l : ℕ} {q r : G}
    (hw : (supp X).card ≤ w) (hl : keys.length ≤ w) (hs : ∀ x ∈ keys, x ∈ supp X)
    (hq : keys[j]? = some q) (hr : keys[l]? = some r)
    (is : List ℕ) (hi : ∀ i ∈ is, i < keys.length) :
    ∃ k, flags keys.length j l (counts (flatCounts X keys keys)) is =
      some (is.map (fun i => (keys[i]?.map fun x => decide (x ∈ candidatePool (supp X) q r)).getD false),k) ∧
      k ≤ is.length*bitCap w := by
  induction is with
  | nil => exact ⟨0,rfl,Nat.zero_le _⟩
  | cons i is ih =>
    have hi' := hi i (by simp)
    have hx := List.getElem?_eq_getElem hi'
    obtain ⟨k,hk,hc⟩ := anchorBit_spec X keys hw hl (hs _ (List.getElem_mem hi')) hx hq hr
    obtain ⟨v,hv,cv⟩ := ih (fun a ha => hi a (List.mem_cons_of_mem _ ha))
    refine ⟨k+v,?_,?_⟩
    · simp [flags,hk,hv,hx]
    · rw [List.length_cons,Nat.succ_mul,add_comm (is.length*_)]
      exact Nat.add_le_add hc cv

def selectMask (keys : List G) (V : Finset G) : Stream := keys.map (fun x => decide (x ∈ V))

omit [AddCommGroup G] in
theorem map_indices (keys : List G) (V : Finset G) :
    (List.range keys.length).map (fun i => (keys[i]?.map fun x => decide (x ∈ V)).getD false) =
      selectMask keys V := by
  apply List.ext_getElem
  · simp [selectMask]
  · intro i h h'
    have hi : i < keys.length := by simpa using h
    simp [selectMask,List.getElem?_eq_getElem hi]

theorem pool_bits (X : Finset G) (keys : List G) {w j l : ℕ} {q r : G}
    (hw : (supp X).card ≤ w) (hl : keys.length ≤ w) (hs : ∀ x ∈ keys, x ∈ supp X)
    (hq : keys[j]? = some q) (hr : keys[l]? = some r) :
    ∃ k, flags keys.length j l (counts (flatCounts X keys keys)) (List.range keys.length) =
      some (selectMask keys (candidatePool (supp X) q r),k) ∧ k ≤ w*bitCap w := by
  obtain ⟨k,he,hb⟩ := flags_spec X keys hw hl hs hq hr (List.range keys.length)
    (fun _ h => List.mem_range.mp h)
  rw [map_indices] at he
  rw [List.length_range] at hb
  exact ⟨k,he,hb.trans (Nat.mul_le_mul_right _ hl)⟩

end PhaseRecovery.Tape.KeyExpr
#print axioms PhaseRecovery.Tape.KeyExpr.anchorBit_spec
#print axioms PhaseRecovery.Tape.KeyExpr.flags_spec
#print axioms PhaseRecovery.Tape.KeyExpr.map_indices
#print axioms PhaseRecovery.Tape.KeyExpr.pool_bits
