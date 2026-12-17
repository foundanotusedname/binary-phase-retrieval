import Pilot.PhaseRecovery.TapeScreen
import Pilot.PhaseRecovery.TapeCanonical

open Finset
namespace PhaseRecovery.Tape.KeyExpr
open Uniform LinearPool
variable {G : Type} [AddCommGroup G] [LinearOrder G]

/-- Use the actual decoded Boolean rows as the input to integer elimination. -/
def trialRows (S : Finset G) (T : G → ℕ) (bs : List Stream) (k B : ℕ) :=
  (S.image fun d => ({0,d} : Finset G)) ∪
    ((restoreRows S bs).biUnion fun V =>
      if T 0 ≤ V.card ∧ V.card ≤ T 0+k then integerPool V T B else ∅)

def fromRows (flag : Bool) (S : Finset G) (T : G → ℕ) (bs : List Stream) :=
  let L := trialRows S T bs (readSlack S T) (readBudget S T)
  (L.filter (fun Y => verify S T Y = true)).image (orderedKey flag)

theorem trialRows_eq (S : Finset G) (T : G → ℕ) (bs : List Stream)
    (hs : ∀ V, V ∈ restoreRows S bs ↔ ∃ q ∈ S, ∃ r ∈ S, V = candidatePool S q r) (k B : ℕ) :
    trialRows S T bs k B = integerTrials S T k B := by
  unfold trialRows integerTrials
  congr 1
  ext Z
  rw [mem_biUnion,mem_biUnion]
  constructor
  · rintro ⟨V,hv,hz⟩
    obtain ⟨q,hq,r,hr,rfl⟩ := (hs V).mp hv
    exact ⟨(q,r),mem_product.mpr ⟨hq,hr⟩,hz⟩
  · rintro ⟨⟨q,r⟩,hp,hz⟩
    obtain ⟨hq,hr⟩ := mem_product.mp hp
    exact ⟨candidatePool S q r,(hs _).mpr ⟨q,hq,r,hr,rfl⟩,hz⟩

theorem fromRows_eq (flag : Bool) (X : Finset G) (bs : List Stream)
    (hs : ∀ V, V ∈ restoreRows (supp X) bs ↔
      ∃ q ∈ supp X, ∃ r ∈ supp X, V = candidatePool (supp X) q r) :
    fromRows flag (supp X) (C X) bs = fromTable flag (supp X) (C X) := by
  have h : (fun d => (Scan.lookup (supp X) (C X) d).1) = C X := funext (Scan.lookup_spec X)
  unfold fromRows fromTable
  rw [h,trialRows_eq (supp X) (C X) bs hs]
  rfl

theorem realized_16B (qs : List ℕ) (X : Finset (Space qs)) (s : Stream) (hi : Input qs X s)
    (hx : X.Nonempty) (flag : Bool) :
    ∃ bs k, allPools s = some (bs,k) ∧ k ≤ allCap s.length ∧
    let D := fromRows flag (supp X) (C X) bs
    (∀ Y ∈ D, C X = C Y) ∧
    (∀ Z : Finset (Space qs), C X = C Z → ∃! Y, Y ∈ D ∧ related flag Z Y) ∧
    D.card ≤ (supp X).card+(supp X).card^2*2^freeBudget X := by
  obtain ⟨bs,k,he,_,_,hk,hs⟩ := allPools_spec qs X s hi
  refine ⟨bs,k,he,hk,?_⟩
  dsimp only
  rw [fromRows_eq flag X bs hs]
  exact fromTable_16B flag X hx (C X) (fun _ _ => rfl)

end PhaseRecovery.Tape.KeyExpr
#print axioms PhaseRecovery.Tape.KeyExpr.trialRows_eq
#print axioms PhaseRecovery.Tape.KeyExpr.fromRows_eq
#print axioms PhaseRecovery.Tape.KeyExpr.realized_16B
