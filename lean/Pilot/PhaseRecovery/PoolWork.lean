import Pilot.PhaseRecovery.MeterSweep
import Pilot.PhaseRecovery.InputTable

open Finset Matrix
namespace PhaseRecovery.LinearPool
variable {G : Type*} [AddCommGroup G] [LinearOrder G]

theorem pivotOrder_length (V L : Finset G) :
    (pivotOrder V L).length = (rows V (V \ L)).card * (V \ L).card := by
  have aux (xs : List ↥(rows V (V \ L))) (ys : List ↥(V \ L)) :
      (xs.product ys).length = xs.length * ys.length := by
    induction xs with
    | nil => simp [List.product]
    | cons x xs ih =>
      change ((ys.map (fun y => (x,y))) ++ xs.product ys).length = _
      rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [pivotOrder,aux]
  simp

theorem pivotOrder_bound (V L : Finset G) : (pivotOrder V L).length ≤ V.card^2 * V.card := by
  rw [pivotOrder_length]
  exact Nat.mul_le_mul ((card_le_card sdiff_subset).trans (table_size V)) (card_le_card sdiff_subset)

def poolCharge (V : Finset G) (T : G → ℕ) : ℕ :=
  let L := forced V T
  Elim.sweepCharge (intDesign V L) (intRhs V L T) (pivotOrder V L) (T 0 + 2)

def overhead (s : ℕ) :=
  s * ((s^2*s)*(Elim.rowOps s+3) + Elim.pivotOps s) * (4*(s+(s+2)+2)^2+1)^2

theorem pool_charge_bound (V : Finset G) (T : G → ℕ) (s : ℕ)
    (hv : V.card ≤ s) (hn : T 0 ≤ s) : poolCharge V T ≤ overhead s := by
  let L := forced V T
  have h := Elim.sweep_charge_le (intDesign V L) (intRhs V L T) (pivotOrder V L) (T 0 + 2)
  simp only [Fintype.card_coe] at h
  have ho : (pivotOrder V L).length ≤ s^2*s := (pivotOrder_bound V L).trans (by gcongr)
  have hw : (V \ L).card ≤ s := (card_le_card sdiff_subset).trans hv
  refine h.trans ?_
  unfold overhead Elim.pivotOps Elim.rowOps
  gcongr

def allSweeps (S : Finset G) (T : G → ℕ) (k : ℕ) : ℕ :=
  ∑ p ∈ S ×ˢ S,
    let V := candidatePool S p.1 p.2
    if T 0 ≤ V.card ∧ V.card ≤ T 0 + k then poolCharge V T else 0

theorem all_sweeps_bound (S : Finset G) (T : G → ℕ) (k : ℕ) :
    allSweeps S T k ≤ S.card^2 * overhead S.card := by
  calc
    _ ≤ ∑ _p ∈ S ×ˢ S, overhead S.card := by
      unfold allSweeps
      apply sum_le_sum
      intro p _
      dsimp only
      split
      · rename_i h
        exact pool_charge_bound _ _ _ (candidate_size S p.1 p.2)
          (h.1.trans (candidate_size S p.1 p.2))
      · exact Nat.zero_le _
    _ = _ := by simp [pow_two]

theorem table_sweeps (X : Finset G) (records : G → ℕ)
    (hr : ∀ d ∈ supp X, records d = C X d) :
    let S := supp X
    let T := fun d => (Scan.lookup S records d).1
    allSweeps S T (readSlack S T) ≤ (X.card^2)^2 * overhead (X.card^2) ∧
    ∀ p ∈ S ×ˢ S,
      let V := candidatePool S p.1 p.2
      let L := forced V T
      (Elim.metered (intDesign V L) (intRhs V L T) (pivotOrder V L)
        (Fintype.card ↥(V \ L)) (Elim.initial _ _)).1 = integerState V L (C X) := by
  have ht : (fun d => (Scan.lookup (supp X) records d).1) = C X := by
    funext d
    rw [← Scan.lookup_spec X d]
    exact sum_congr rfl fun i hi => by rw [hr i hi]
  dsimp only
  rw [ht]
  constructor
  · refine (all_sweeps_bound _ _ _).trans ?_
    have h := table_size X
    unfold overhead Elim.pivotOps Elim.rowOps
    gcongr
  · intro p _
    exact Elim.metered_eq _ _ _ _ _

end PhaseRecovery.LinearPool
#print axioms PhaseRecovery.LinearPool.all_sweeps_bound
#print axioms PhaseRecovery.LinearPool.table_sweeps
