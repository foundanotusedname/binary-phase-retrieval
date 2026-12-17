import Pilot.PhaseRecovery.UniformExponent
import Pilot.PhaseRecovery.ThresholdMax

open Finset
namespace PhaseRecovery.Uniform
open Encoding LinearPool Lattice

/-- The arbitrary subroutine is invoked on just the promised instance.
The reduction is quantified over its actual answer function and charge. -/
theorem any_line_solver (P : ℕ → ℕ → ℕ → Prop) (d : ℕ)
    (f : Solver ℤ) (c : Charge ℤ) (Q : Polynomial ℕ) (hr : Recovers P f)
    (hc : ∀ X : Finset ℤ, X.Nonempty → P X.card (E X) (M X) →
      c (supp X) (C X) ≤ Q.eval (lineLength (supp X))) :
    Recovers P (transfer (fun S : Finset (Fin d → ℤ) => code (radius S)) f) ∧
    ∀ X : Finset (Fin d → ℤ), X.Nonempty → P X.card (E X) (M X) →
      liftCost c (supp X) (C X) ≤ (forwardPolynomial d Q).eval (latticeLength (supp X)) := by
  refine ⟨to_lattice d P f hr,?_⟩
  intro X hx hp
  have hi := code_inj_sums (radius_pos (supp X)) (box_radius (supp X))
  obtain ⟨Y,hy,hn,he,hm,hs,ht⟩ := reduction_witness hx hi (C X) (fun _ _ => rfl)
  have hb := hc Y ⟨0,hy⟩ (by rwa [hn,he,hm])
  rw [hs,ht] at hb
  exact forward_bound _ _ _ hb

theorem any_grid_solver (P : ℕ → ℕ → ℕ → Prop) {d : ℕ} (i : Fin d)
    (f : Solver (Fin d → ℤ)) (c : Charge (Fin d → ℤ)) (Q : Polynomial ℕ) (hr : Recovers P f)
    (hc : ∀ X : Finset (Fin d → ℤ), X.Nonempty → P X.card (E X) (M X) →
      c (supp X) (C X) ≤ Q.eval (latticeLength (supp X))) :
    Recovers P (transfer (fun _ => axis i) f) ∧
    ∀ X : Finset ℤ, X.Nonempty → P X.card (E X) (M X) →
      projectCost i c (supp X) (C X) ≤ (reversePolynomial d Q).eval (lineLength (supp X)) := by
  refine ⟨to_line i P f hr,?_⟩
  intro X hx hp
  have hi : Set.InjOn (axis i) (sums (supp X)) := (axis_injective i).injOn
  obtain ⟨Y,hy,hn,he,hm,hs,ht⟩ := reduction_witness hx hi (C X) (fun _ _ => rfl)
  have hb := hc Y ⟨0,hy⟩ (by rwa [hn,he,hm])
  rw [hs,ht] at hb
  exact reverse_bound i _ _ _ hb

/-- Any recovery class containing the explicit scan and requiring uniqueness
has exactly the same exponents, including the endpoint. -/
theorem cyclic_all (A : Set ℝ) (scan : cyclicScanExponents ⊆ A)
    (unique : ∀ ξ ∈ A, CyclicThreshold ξ) :
    A = Set.Iic (5/2 : ℝ) ∧ sSup A = (5/2 : ℝ) := by
  have e : A = Set.Iic (5/2 : ℝ) := by
    rw [cyclic_scan_eq] at scan
    exact Set.Subset.antisymm (fun ξ hx => (cyclic_exponent_iff ξ).mp (unique ξ hx)) scan
  exact ⟨e, e ▸ csSup_Iic⟩

end PhaseRecovery.Uniform
#print axioms PhaseRecovery.Uniform.any_line_solver
#print axioms PhaseRecovery.Uniform.any_grid_solver
#print axioms PhaseRecovery.Uniform.cyclic_all
