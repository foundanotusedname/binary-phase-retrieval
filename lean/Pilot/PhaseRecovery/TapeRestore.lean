import Pilot.PhaseRecovery.TapeAnchor

open Finset
namespace PhaseRecovery.Tape.KeyExpr
open Uniform LinearPool

/-- Each pair of support keys is accessible by its two column indices. -/
theorem pool_restore (qs : List ℕ) (X : Finset (Space qs)) (s : Stream) (hi : Input qs X s)
    {q r : Space qs} (hq : q ∈ supp X) (hr : r ∈ supp X) :
    ∃ j l bs k, j < (supp X).card ∧ l < (supp X).card ∧ poolInput j l s = some (bs,k) ∧
      bs.length = (supp X).card ∧ restore (supp X) bs = candidatePool (supp X) q r ∧
      k ≤ poolCap s.length := by
  let keys := (supp X).sort (· ≤ ·)
  have hq' : q ∈ keys := (Finset.mem_sort _).mpr hq
  have hr' : r ∈ keys := (Finset.mem_sort _).mpr hr
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp hq'
  obtain ⟨l,hl,el⟩ := List.mem_iff_getElem.mp hr'
  have eq : keys[j]? = some q := (List.getElem?_eq_getElem hj).trans (congrArg some ej)
  have er : keys[l]? = some r := (List.getElem?_eq_getElem hl).trans (congrArg some el)
  obtain ⟨k,he,hk⟩ := poolInput_spec qs X s hi eq er
  have hlen : keys.length = (supp X).card := by simp [keys]
  refine ⟨j,l,_,k,hj.trans_eq hlen,hl.trans_eq hlen,he,?_,?_,hk⟩
  · simp [selectMask]
  · exact restore_mark (show candidatePool (supp X) q r ⊆ supp X from Finset.filter_subset _ _)

theorem third_pool_input (qs : List ℕ) (X : Finset (Space qs)) (s : Stream) (hi : Input qs X s)
    {a b c : Space qs} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) :
    ∃ j l bs k, j < (supp X).card ∧ l < (supp X).card ∧ poolInput j l s = some (bs,k) ∧
      bs.length = (supp X).card ∧ restore (supp X) bs = (thirdPool X a b c).image (fun x => -a+x) ∧
      k ≤ poolCap s.length := by
  rw [← pool_normalize]
  exact pool_restore qs X s hi (pair_diff ha hb) (pair_diff ha hc)

end PhaseRecovery.Tape.KeyExpr
#print axioms PhaseRecovery.Tape.KeyExpr.pool_restore
#print axioms PhaseRecovery.Tape.KeyExpr.third_pool_input
