import Pilot.PhaseRecovery.OrderedKey
import Pilot.PhaseRecovery.Scan
import Pilot.PhaseRecovery.PolynomialTrials

open Finset Filter Real
namespace PhaseRecovery.LinearPool
variable {G : Type*} [AddCommGroup G] [LinearOrder G]

def readE (S : Finset G) (T : G → ℕ) : ℕ :=
  ∑ d ∈ S, T d * (if d = 0 then 0 else T d - 1)

def readM (S : Finset G) (T : G → ℕ) : ℕ :=
  (∑ u ∈ S, ∑ v ∈ S, T u * T v * T (u-v)) + 9 * (T 0)^2 - (6 * (T 0)^3 + 4 * T 0)

def readH (S : Finset G) (T : G → ℕ) : ℕ :=
  let e := T 0 * (T 0 - 1)
  let w := ∑ d ∈ S, if d = 0 then 0 else T d * (S.filter fun z => z-d ∈ S).card
  min (readM S T) (w + 2*e + readE S T - 2*T 0*e)

def readSlack (S : Finset G) (T : G → ℕ) := (2*readH S T+readE S T)/(T 0*(T 0-1))

def readBudget (S : Finset G) (T : G → ℕ) :=
  budget (T 0) (cap (T 0) (readSlack S T) (readE S T)) (readE S T)

theorem read_parameters (X : Finset G) :
    readSlack (supp X) (C X) = poolSlack X ∧ readBudget (supp X) (C X) = freeBudget X := by
  have hn : C X 0 = X.card := by
    unfold C
    rw [filter_true_of_mem (fun y hy => by simpa using hy)]
  have he : readE (supp X) (C X) = E X := (E_table X).symm
  have hm : readM (supp X) (C X) = M X := by
    unfold readM
    rw [hn,← M_table,Nat.add_sub_cancel]
  have hh : readH (supp X) (C X) = H X := by
    unfold readH
    rw [hn,he,hm]
    rfl
  have hk : readSlack (supp X) (C X) = poolSlack X := by
    unfold readSlack
    rw [hn,he,hh]
    rfl
  exact ⟨hk,by unfold readBudget; rw [hn,he,hk]; rfl⟩

/-- The single input is a finite dictionary of positive counts. Lookups outside
its domain return zero. The order on keys need not respect group addition. -/
def fromTable (flag : Bool) (S : Finset G) (records : G → ℕ) : Finset (Finset G) :=
  let T := fun d => (Scan.lookup S records d).1
  (integerEnumerate S T (readSlack S T) (readBudget S T)).image (orderedKey flag)

theorem fromTable_16B (flag : Bool) (X : Finset G) (hx : X.Nonempty)
    (records : G → ℕ) (hr : ∀ d ∈ supp X, records d = C X d) :
    let D := fromTable flag (supp X) records
    (∀ Z ∈ D, C X = C Z) ∧ (∀ Z : Finset G, C X = C Z → ∃! Y, Y ∈ D ∧ related flag Z Y) ∧
    D.card ≤ (supp X).card + (supp X).card^2 * 2^freeBudget X := by
  have ht : (fun d => (Scan.lookup (supp X) records d).1) = C X := by
    funext d
    rw [← Scan.lookup_spec X d]
    exact sum_congr rfl fun i hi => by rw [hr i hi]
  unfold fromTable
  rw [ht]
  dsimp only
  rw [(read_parameters X).1,(read_parameters X).2]
  exact ordered_classes flag X hx

theorem fromTable_polynomial (a : ℝ) (ha : 0 < a) :
    ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, ∀ X : Finset G, X.card = n →
      (M X:ℝ) ≤ a*(n:ℝ)^(5/2:ℝ)*√(log n) → ∀ flag records, (∀ i ∈ supp X, records i = C X i) →
      (fromTable flag (supp X) records).card ≤ n^d := by
  obtain ⟨d,hd⟩ := choices_polynomial (G := G) a ha
  refine ⟨(4+d)+1,?_⟩
  filter_upwards [hd,eventually_ge_atTop 2] with n h hn X hx hm flag records hr
  have hs : (supp X).card ≤ n^2 := (table_size X).trans_eq (by rw [hx])
  have hpow := h X hx hm
  calc
    _ ≤ _ := (fromTable_16B flag X (card_pos.mp (by omega)) records hr).2.2
    _ ≤ n^2 + (n^2)^2*n^d := by gcongr
    _ ≤ n^(4+d) + n^(4+d) := by
      rw [← pow_mul,← pow_add]
      exact Nat.add_le_add (Nat.pow_le_pow_right (by omega) (by omega)) le_rfl
    _ = n^(4+d)*2 := by ring
    _ ≤ _ := by rw [pow_succ n (4+d)]; exact Nat.mul_le_mul_left _ hn

end PhaseRecovery.LinearPool
#print axioms PhaseRecovery.LinearPool.fromTable_16B
#print axioms PhaseRecovery.LinearPool.fromTable_polynomial
