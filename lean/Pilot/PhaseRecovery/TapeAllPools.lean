import Pilot.PhaseRecovery.TapeRestore

open Finset
namespace PhaseRecovery.Tape.KeyExpr
open Uniform LinearPool

def indexPairs (w : ℕ) := (List.range w).product (List.range w)

theorem indexPairs_mem {w j l : ℕ} : (j,l) ∈ indexPairs w ↔ j < w ∧ l < w := by
  simp [indexPairs]

theorem indexPairs_length (w : ℕ) : (indexPairs w).length = w^2 := by
  have aux (xs : List ℕ) : (xs.product (List.range w)).length = xs.length*w := by
    induction xs with
    | nil => simp [List.product]
    | cons x xs ih =>
      change (((List.range w).map (fun y => (x,y))) ++ xs.product (List.range w)).length = _
      rw [List.length_append,List.length_map,List.length_range,ih,List.length_cons,Nat.succ_mul,add_comm]
  rw [indexPairs,aux,List.length_range,sq]

/-- Enumerate pairs in row-major order. Reparse the input for each pair. -/
def listPools (s : Stream) : List (ℕ × ℕ) → Option (List Stream × ℕ)
  | [] => some ([],0)
  | (j,l)::ps => do
    let (b,k) ← poolInput j l s
    let (rest,u) ← listPools s ps
    return (b::rest,k+u)

theorem listPools_spec (s : Stream) (ps : List (ℕ × ℕ)) (w t : ℕ)
    (h : ∀ p ∈ ps, ∃ b k, poolInput p.1 p.2 s = some (b,k) ∧ b.length = w ∧ k ≤ t) :
    ∃ bs k, listPools s ps = some (bs,k) ∧ bs.length = ps.length ∧
      (∀ b ∈ bs, b.length = w) ∧ k ≤ ps.length*t ∧
      (∀ b, b ∈ bs ↔ ∃ p ∈ ps, ∃ z, poolInput p.1 p.2 s = some (b,z)) := by
  induction ps with
  | nil => exact ⟨[],0,rfl,rfl,by simp,Nat.zero_le _,by simp⟩
  | cons p ps ih =>
    obtain ⟨b,k,hb,hw,hk⟩ := h p (by simp)
    obtain ⟨ds,z,hd,hl,he,hz,hi⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    refine ⟨b::ds,k+z,?_,by simp [hl],?_,?_,?_⟩
    · rw [show p = (p.1,p.2) from rfl, listPools]
      simp [hb,hd]
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact hw
      · exact he _ hu
    · rw [List.length_cons,Nat.succ_mul,add_comm (ps.length*t)]
      exact Nat.add_le_add hk hz
    · intro u
      rw [List.mem_cons,hi]
      constructor
      · rintro (rfl|⟨a,ha,x,hx⟩)
        · exact ⟨p,by simp,k,hb⟩
        · exact ⟨a,List.mem_cons_of_mem _ ha,x,hx⟩
      · rintro ⟨a,ha,x,hx⟩
        rcases List.mem_cons.mp ha with rfl|ha
        · exact Or.inl (Prod.mk.inj (Option.some.inj (hx.symm.trans hb))).1
        · exact Or.inr ⟨a,ha,x,hx⟩

/-- Obtain the iteration bound from the self-delimiting records. -/
def allPools (s : Stream) : Option (List Stream × ℕ) := do
  let ⟨qs,t,h⟩ ← parseHead s
  let u := splitRows (coordMeter qs) t
  let (bs,k) ← listPools s (indexPairs u.1.length)
  return (bs,h+u.2+k)

def allCap (t : ℕ) := t+2*t+t^2*poolCap t

theorem valid_pair (qs : List ℕ) (X : Finset (Space qs)) (s : Stream) (hi : Input qs X s)
    (p : ℕ × ℕ) (hp : p ∈ indexPairs (supp X).card) :
    ∃ b k, poolInput p.1 p.2 s = some (b,k) ∧ b.length = (supp X).card ∧ k ≤ poolCap s.length ∧
      ∃ q ∈ supp X, ∃ r ∈ supp X, restore (supp X) b = candidatePool (supp X) q r := by
  let keys := (supp X).sort (· ≤ ·)
  have hl : keys.length = (supp X).card := by simp [keys]
  have hpl : p.1 < (supp X).card ∧ p.2 < (supp X).card := indexPairs_mem.mp hp
  obtain ⟨hj,hl'⟩ := hpl
  have h₁ : p.1 < keys.length := hj.trans_eq hl.symm
  have h₂ : p.2 < keys.length := hl'.trans_eq hl.symm
  obtain ⟨k,he,hk⟩ := poolInput_spec qs X s hi (List.getElem?_eq_getElem h₁) (List.getElem?_eq_getElem h₂)
  refine ⟨_,k,he,by simp [selectMask],hk,keys[p.1],(Finset.mem_sort _).mp (List.getElem_mem h₁),
    keys[p.2],(Finset.mem_sort _).mp (List.getElem_mem h₂),?_⟩
  exact restore_mark (show candidatePool (supp X) keys[p.1] keys[p.2] ⊆ supp X from Finset.filter_subset _ _)

set_option maxHeartbeats 1200000 in
theorem allPools_spec (qs : List ℕ) (X : Finset (Space qs)) (s : Stream) (hi : Input qs X s) :
    ∃ bs k, allPools s = some (bs,k) ∧ bs.length = (supp X).card^2 ∧
      (∀ b ∈ bs, b.length = (supp X).card) ∧ k ≤ allCap s.length ∧
      ∀ V, V ∈ restoreRows (supp X) bs ↔ ∃ q ∈ supp X, ∃ r ∈ supp X, V = candidatePool (supp X) q r := by
  have hs := input_support qs X s hi
  obtain ⟨bs,k,hk,hb,hw,hc,hmem⟩ := listPools_spec s (indexPairs (supp X).card) (supp X).card (poolCap s.length)
    (fun p hp => by
      obtain ⟨b,z,hz,hl,ht,_⟩ := valid_pair qs X s hi p hp
      exact ⟨b,z,hz,hl,ht⟩)
  rw [indexPairs_length] at hb hc
  have hv : ∀ V, V ∈ restoreRows (supp X) bs ↔ ∃ q ∈ supp X, ∃ r ∈ supp X, V = candidatePool (supp X) q r := by
    intro V
    simp only [restoreRows,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨b,hb',rfl⟩
      obtain ⟨p,hp,z,hz⟩ := (hmem b).mp hb'
      obtain ⟨c,v,he,_,_,hv⟩ := valid_pair qs X s hi p hp
      obtain rfl := (Prod.mk.inj (Option.some.inj (he.symm.trans hz))).1
      exact hv
    · rintro ⟨q,hq,r,hr,rfl⟩
      obtain ⟨j,l,b,z,hj,hl,he,_,hv,_⟩ := pool_restore qs X s hi hq hr
      exact ⟨b,(hmem b).mpr ⟨(j,l),indexPairs_mem.mpr ⟨hj,hl⟩,z,he⟩,hv⟩
  obtain ⟨xs,hp,rfl⟩ := hi
  have hu := splitRows_exact (coord_meter qs) _ _ xs hp
  have hn := rows_count qs X xs hp
  rw [allPools,parseHead_spec]
  simp only [Option.bind_eq_bind,Option.bind,hu,hn,hk]
  refine ⟨bs,_,rfl,hb,hw,?_,hv⟩
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) (hc.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs 2)))
  · rw [List.length_append]; exact Nat.le_add_right _ _
  · rw [List.length_append]; exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

/-- The exhaustive binary procedure actually emits a pool passing the strict test. -/
theorem allPools_15A (qs : List ℕ) (X : Finset (Space qs)) (s : Stream) (hi : Input qs X s)
    (hn : 3 ≤ X.card) (hm : 256^2*M X^2 ≤ X.card^5) :
    ∃ bs k, allPools s = some (bs,k) ∧ k ≤ allCap s.length ∧
    ∃ V ∈ restoreRows (supp X) bs, ∃ a : Space qs,
      let Y := X.image (fun x => a+x)
      Y ⊆ V ∧ 4*(V \ Y).card*E Y < (Y.card-((V \ Y).card^2+4*(V \ Y).card))^2 := by
  obtain ⟨bs,k,he,_,_,hk,hv⟩ := allPools_spec qs X s hi
  obtain ⟨q,hq,r,hr,a,ha⟩ := good_candidate X hn hm
  exact ⟨bs,k,he,hk,candidatePool (supp X) q r,(hv _).mpr ⟨q,hq,r,hr,rfl⟩,a,ha⟩

end PhaseRecovery.Tape.KeyExpr
#print axioms PhaseRecovery.Tape.KeyExpr.indexPairs_mem
#print axioms PhaseRecovery.Tape.KeyExpr.indexPairs_length
#print axioms PhaseRecovery.Tape.KeyExpr.listPools_spec
#print axioms PhaseRecovery.Tape.KeyExpr.valid_pair
#print axioms PhaseRecovery.Tape.KeyExpr.allPools_spec
#print axioms PhaseRecovery.Tape.KeyExpr.allPools_15A
