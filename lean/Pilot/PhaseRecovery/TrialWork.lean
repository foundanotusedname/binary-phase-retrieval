import Pilot.PhaseRecovery.PoolWork

/-! Charge all free-bit assignments, including duplicates and rejected candidates.
All canonicalization and table tests may be run before merging duplicate outputs. -/
open Finset Filter Real
namespace PhaseRecovery.LinearPool
variable {G : Type*} [AddCommGroup G] [LinearOrder G]

theorem restore_sub (V : Finset G) (T : G → ℕ) (Y : Finset ↥(V \ forced V T)) :
    restore V (forced V T) Y ⊆ V := by
  intro i hi
  rcases mem_union.mp hi with h|h
  · exact (mem_filter.mp h).1
  · obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact (mem_sdiff.mp j.property).1

def decodeCharge (s : ℕ) (V : Finset G) (T : G → ℕ) (J : Finset ↥(V \ forced V T)) : ℕ :=
  (V \ forced V T).card * (J.card+2) * (4*(s+(s+2)+2)^2+1)^2 + 2*s

def decodeCap (s : ℕ) := s*(s+2)*(4*(s+(s+2)+2)^2+1)^2 + 2*s

theorem decode_bound (s : ℕ) (V : Finset G) (T : G → ℕ) (hv : V.card ≤ s)
    (J : Finset ↥(V \ forced V T)) : decodeCharge s V T J ≤ decodeCap s := by
  have h : (V \ forced V T).card ≤ s := (card_le_card sdiff_subset).trans hv
  have hj : J.card ≤ s := (card_le_univ J).trans (by simpa only [Fintype.card_coe] using h)
  unfold decodeCharge decodeCap
  gcongr

def perPool (S V : Finset G) (T : G → ℕ) (B : ℕ) : ℕ :=
  let L := forced V T
  let t := integerState V L T
  if (Elim.free t).card ≤ B then
    ∑ J ∈ (Elim.free t).powerset,
      (decodeCharge S.card V T J + (Scan.check S T (restore V L (Elim.readBits t J))).2)
  else 0

theorem perPool_le (S V : Finset G) (T : G → ℕ) (B : ℕ) (hv : V.card ≤ S.card) :
    perPool S V T B ≤ 2^B * (decodeCap S.card + Scan.checkCost S.card) := by
  unfold perPool
  dsimp only
  split
  · rename_i h
    let t := integerState V (forced V T) T
    calc
      _ ≤ ∑ _J ∈ (Elim.free t).powerset, (decodeCap S.card + Scan.checkCost S.card) := by
        apply sum_le_sum
        intro J _
        exact Nat.add_le_add (decode_bound _ V T hv J)
          (Scan.check_bound S T _ le_rfl ((card_le_card (restore_sub V T _)).trans hv))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,card_powerset]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)
  · exact Nat.zero_le _

def allAssignments (S : Finset G) (T : G → ℕ) (k B : ℕ) : ℕ :=
  ∑ p ∈ S ×ˢ S,
    let V := candidatePool S p.1 p.2
    if T 0 ≤ V.card ∧ V.card ≤ T 0+k then perPool S V T B else 0

theorem allAssignments_le (S : Finset G) (T : G → ℕ) (k B : ℕ) :
    allAssignments S T k B ≤ S.card^2 * (2^B * (decodeCap S.card + Scan.checkCost S.card)) := by
  calc
    _ ≤ ∑ _p ∈ S ×ˢ S, (2^B * (decodeCap S.card + Scan.checkCost S.card)) := by
      unfold allAssignments
      apply sum_le_sum
      intro p _
      dsimp only
      split
      · exact perPool_le _ _ _ _ (candidate_size _ _ _)
      · exact Nat.zero_le _
    _ = _ := by simp [pow_two]

theorem allAssignments_poly (a : ℝ) (ha : 0 < a) :
    ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, ∀ X : Finset G, X.card = n →
      (M X:ℝ) ≤ a*(n:ℝ)^(5/2:ℝ)*√(log n) →
      allAssignments (supp X) (C X) (poolSlack X) (freeBudget X) ≤
        (n^2)^2 * (n^d * (decodeCap (n^2) + Scan.checkCost (n^2))) := by
  obtain ⟨d,hd⟩ := choices_polynomial (G := G) a ha
  refine ⟨d,?_⟩
  filter_upwards [hd] with n h X hx hm
  have hs : (supp X).card ≤ n^2 := (table_size X).trans_eq (by rw [hx])
  have he := h X hx hm
  refine (allAssignments_le _ _ _ _).trans ?_
  have hv : Scan.checkCost (supp X).card ≤ Scan.checkCost (n^2) := by
    have hr : Scan.rowCost (supp X).card ≤ Scan.rowCost (n^2) := by unfold Scan.rowCost; gcongr
    have hf := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right 3 hs) hr) 1) 1
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul hs hf)
      (Nat.mul_le_mul (Nat.mul_le_mul hs hs) (Nat.add_le_add_right hf 1))) 1
  have hd' : decodeCap (supp X).card ≤ decodeCap (n^2) := by unfold decodeCap; gcongr
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hs 2) (Nat.mul_le_mul he (Nat.add_le_add hd' hv))

end PhaseRecovery.LinearPool
#print axioms PhaseRecovery.LinearPool.allAssignments_le
#print axioms PhaseRecovery.LinearPool.allAssignments_poly
