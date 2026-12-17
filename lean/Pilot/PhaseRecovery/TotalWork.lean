import Pilot.PhaseRecovery.TrialWork
import Pilot.PhaseRecovery.CanonicalWork
import Pilot.PhaseRecovery.Preparation
import Pilot.PhaseRecovery.AssignmentSize

open Finset Filter Real
namespace PhaseRecovery.LinearPool
variable {G : Type*} [AddCommGroup G] [LinearOrder G]

/-- Full scans for counts, mixed shifts, and the width sum, followed by the
fixed arithmetic of the two tests. One sparse-table lookup costs 3s. -/
def parameterWork (S : Finset G) : ℕ :=
  (∑ _d ∈ S, (6*S.card+4)) + (∑ _p ∈ S ×ˢ S, (9*S.card+5)) +
  (∑ _d ∈ S, (3*S.card+4+S.card*(S.card+2))) + 60*(3*S.card+1)

def parameterCap (s : ℕ) :=
  s*(6*s+4) + s^2*(9*s+5) + s*(3*s+4+s*(s+2)) + 60*(3*s+1)

omit [AddCommGroup G] [LinearOrder G] in
theorem parameters_exact (S : Finset G) : parameterWork S = parameterCap S.card := by
  simp [parameterWork,parameterCap,pow_two]

def shortWork (S : Finset G) (T : G → ℕ) : ℕ :=
  ∑ d ∈ S, ((Scan.check S T {0,d}).2 + 3)

theorem short_le (S : Finset G) (T : G → ℕ) :
    shortWork S T ≤ S.card*(Scan.checkCost (S.card+2)+3) := by
  calc
    _ ≤ ∑ _d ∈ S, (Scan.checkCost (S.card+2)+3) := by
      unfold shortWork
      refine sum_le_sum fun d _ => Nat.add_le_add_right (Scan.check_bound _ _ _ (by omega) ?_) _
      exact (card_insert_le _ _).trans (by simp)
    _ = _ := by simp

def totalWork (flag : Bool) (S : Finset G) (records : G → ℕ) : ℕ :=
  let T := fun d => (Scan.lookup S records d).1
  let k := readSlack S T
  let B := readBudget S T
  parameterWork S + shortWork S T + preparation S T k + allSweeps S T k +
    allAssignments S T k B + groupWork flag (integerEnumerate S T k B)

def totalCap (s u : ℕ) :=
  let m := s+s^2*u
  parameterCap s + s*(Scan.checkCost (s+2)+3) + prepCap s + s^2*overhead s +
    s^2*(u*(decodeCap s + Scan.checkCost s)) + m*(keyCap s + m*(s+1))

theorem work_le (flag : Bool) (X : Finset G) (hx : X.Nonempty) (records : G → ℕ)
    (hr : ∀ d ∈ supp X, records d = C X d) :
    totalWork flag (supp X) records ≤ totalCap (supp X).card (2^freeBudget X) := by
  have ht : (fun d => (Scan.lookup (supp X) records d).1) = C X := by
    funext d
    rw [← Scan.lookup_spec X d]
    exact sum_congr rfl fun i hi => by rw [hr i hi]
  have hn := input_count X
  have hg := table_groupWork flag X hx
  dsimp only at hg
  unfold totalWork totalCap
  rw [ht]
  dsimp only
  rw [(read_parameters X).1,(read_parameters X).2,parameters_exact]
  apply Nat.add_le_add
  · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
      (short_le _ _)) (preparation_le _ _ _)) (all_sweeps_bound _ _ _)) (allAssignments_le _ _ _ _)
  · refine hg.trans ?_
    unfold keyCap
    gcongr

theorem totalCap_mono (s : ℕ) : Monotone (totalCap s) := by
  intro u v huv
  unfold totalCap
  dsimp only
  gcongr

/-- Explicit polynomial in the support size, uniform over both quotient flags
and over the values supplied away from the domain of the input. -/
theorem recovery_work_16B (a : ℝ) (ha : 0 < a) :
    ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, ∀ X : Finset G, X.card = n →
      (M X:ℝ) ≤ a*(n:ℝ)^(5/2:ℝ)*√(log n) → ∀ flag records, (∀ i ∈ supp X, records i = C X i) →
      let D := fromTable flag (supp X) records
      (∀ Z ∈ D, C X = C Z) ∧ (∀ Z : Finset G, C X = C Z → ∃! Y, Y ∈ D ∧ related flag Z Y) ∧
      totalWork flag (supp X) records ≤ totalCap (supp X).card ((supp X).card^d) := by
  obtain ⟨d,hd⟩ := choices_polynomial (G := G) a ha
  refine ⟨d,?_⟩
  filter_upwards [hd,eventually_ge_atTop 1] with n h hn X hx hm flag records hr
  have he : X.Nonempty := card_pos.mp (by omega)
  obtain ⟨hs,hc,_⟩ := fromTable_16B flag X he records hr
  have hsize : n ≤ (supp X).card := hx ▸ input_count X
  refine ⟨hs,hc,(work_le flag X he records hr).trans (totalCap_mono _ ?_)⟩
  exact (h X hx hm).trans (Nat.pow_le_pow_left hsize _)

end PhaseRecovery.LinearPool
#print axioms PhaseRecovery.LinearPool.work_le
#print axioms PhaseRecovery.LinearPool.recovery_work_16B

