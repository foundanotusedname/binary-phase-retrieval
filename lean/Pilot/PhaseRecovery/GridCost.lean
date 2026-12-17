import Pilot.PhaseRecovery.TransferCost
import Pilot.PhaseRecovery.GridRecovery

open Finset Real
namespace PhaseRecovery.Lattice
open LinearPool Encoding

/-- Charge Horner evaluation, decoding, and the actual integer enumerator.
For a valid threshold input all its outputs are equivalent. -/
def gridWork {d : ℕ} (S : Finset (Fin d → ℤ)) (records : (Fin d → ℤ) → ℕ) :=
  let f := code (d := d) (radius S)
  forwardWork S (totalWork true (S.image f) (rekey S records f))

theorem grid_cost {d : ℕ} : ∃ Q : Polynomial ℕ, ∀ X : Finset (Fin d → ℤ), X.Nonempty →
    promise X.card (E X) (M X) → ∀ records, (∀ i ∈ supp X, records i = C X i) →
    gridWork (supp X) records ≤ Q.eval (latticeLength (supp X)) := by
  obtain ⟨P,hP⟩ := line_work
  refine ⟨forwardPolynomial d P,?_⟩
  intro X hx hp T hT
  let S := supp X
  let f := code (d := d) (radius S)
  have hi : Set.InjOn f (sums (supp X)) := code_inj_sums (radius_pos S) (box_radius S)
  obtain ⟨Y,hy,hc,he,hm,hs,ht⟩ := reduction_witness hx hi T hT
  have hp' : promise Y.card (E Y) (M Y) := by rw [hc,he,hm]; exact hp
  have hw := (hP Y ⟨_,hy⟩ hp').trans (nat_eval_mono P (line_count (supp Y)))
  rw [hs,ht] at hw
  exact forward_bound (supp X) P _ hw

theorem grid_records {d : ℕ} (X : Finset (Fin d → ℤ)) (records : (Fin d → ℤ) → ℕ)
    (hr : ∀ i ∈ supp X, records i = C X i) :
    solveGrid d (supp X) records = solveGrid d (supp X) (C X) := by
  have he (f : (Fin d → ℤ) →+ ℤ) : rekey (supp X) records f = rekey (supp X) (C X) f := by
    funext z
    exact sum_congr rfl fun i hi => by rw [hr i hi]
  simp only [solveGrid,transfer,he]

theorem grid_16A {d : ℕ} (hd : 0 < d) :
    ∃ Q : Polynomial ℕ, ∀ X : Finset (Fin d → ℤ), X.Nonempty →
    (M X:ℝ) ≤ (X.card:ℝ)^(5/2:ℝ) * max (1/256:ℝ) (1/10000*√(Real.log X.card)) →
    ∀ records, (∀ i ∈ supp X, records i = C X i) →
    let Y := solveGrid d (supp X) records
    0 ∈ Y ∧ C X = C Y ∧ Congruent X Y ∧
    (∀ Z : Finset (Fin d → ℤ), C X = C Z → Congruent X Z) ∧
    gridWork (supp X) records ≤ Q.eval (latticeLength (supp X)) := by
  obtain ⟨Q,hQ⟩ := grid_cost (d := d)
  refine ⟨Q,?_⟩
  intro X hx hm T hr
  obtain ⟨hz,hc,he⟩ := grid_recovers hd X hx hm
  rw [grid_records X T hr]
  exact ⟨hz,hc,he,fun Z h => lattice_unique hd X Z h hm,hQ X hx hm T hr⟩

end PhaseRecovery.Lattice
#print axioms PhaseRecovery.Lattice.grid_16A
