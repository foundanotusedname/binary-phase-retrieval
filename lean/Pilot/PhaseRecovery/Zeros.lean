import Pilot.PhaseRecovery.OrbitSquare

open MeasureTheory Finset
noncomputable section
namespace PhaseRecovery.Orbit
open Torus

theorem char_inj : Function.Injective (fun t : T => fourier 1 t) := by
  intro t v h
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  simpa only [fourier_one] using h

theorem poly_ne_zero (W : Finset ℤ) (u : ℤ → ℂ) (hu : ∃ w ∈ W, u w ≠ 0) :
    ∃ t : T, poly W u t ≠ 0 := by
  obtain ⟨k,hk,hu⟩ := hu
  by_contra! h
  have he := coeff W u k
  simp only [h,zero_mul,integral_zero,if_pos hk] at he
  exact hu he.symm

theorem finite_zero (W : Finset ℤ) (u : ℤ → ℂ) (hu : ∃ w ∈ W, u w ≠ 0) :
    Set.Finite {t : T | poly W u t = 0} := by
  let D := W.sup Int.natAbs
  let P := sample W u id D
  have hb (w : ℤ) (hw : w ∈ W) : |id w| ≤ (D:ℤ) := by
    have h : w.natAbs ≤ D := le_sup (f := Int.natAbs) hw
    rw [id,abs_le]; omega
  have he (t : T) : P.eval (fourier 1 t) = (fourier 1 t)^D * poly W u t :=
    eval_sample W u id D hb t
  obtain ⟨v,hv⟩ := poly_ne_zero W u hu
  have hp : P ≠ 0 := by
    intro h
    have hn := he v
    rw [h,Polynomial.eval_zero] at hn
    exact mul_ne_zero (pow_ne_zero D (norm_ne_zero_iff.mp (by rw [char_norm]; norm_num))) hv hn.symm
  have hf : Set.Finite {t : T | fourier 1 t ∈ P.roots.toFinset} :=
    P.roots.toFinset.finite_toSet.preimage char_inj.injOn
  refine hf.subset fun t ht => ?_
  change poly W u t = 0 at ht
  change fourier 1 t ∈ P.roots.toFinset
  rw [Multiset.mem_toFinset,Polynomial.mem_roots hp,Polynomial.IsRoot.def,he,ht,mul_zero]

theorem ae_shift_ne (W : Finset ℤ) (u : ℤ → ℂ) (hu : ∃ w ∈ W, u w ≠ 0) (h : T) :
    ∀ᵐ t : T, poly W u (t+h) ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  have hinj : Function.Injective (fun t : T => t+h) := fun _ _ he => add_right_cancel he
  let A := {t : T | poly W u (t+h) = 0}
  have hf : A.Finite := (finite_zero W u hu).preimage hinj.injOn
  have he := UnitAddCircle.measurePreserving_mk 0
  change volume A = 0
  rw [← he.map_eq,Measure.map_apply he.measurable hf.measurableSet,
    Measure.restrict_apply (he.measurable hf.measurableSet)]
  let e := AddCircle.measurableEquivIoc 1 0
  have hb : (e.symm ⁻¹' A).Finite := hf.preimage e.symm.injective.injOn
  apply Set.Finite.measure_zero
  exact (hb.image Subtype.val).subset fun x hx => ⟨⟨x,hx.2⟩,hx.1,rfl⟩
theorem ae_orbit (W : Finset ℤ) (u : ℤ → ℂ) (hu : ∃ w ∈ W, u w ≠ 0) (h : T) :
    ∀ᵐ t : T, ∀ k : ℕ, poly W u (t+k • h) ≠ 0 :=
  ae_all_iff.mpr fun k => ae_shift_ne W u hu (k • h)

end PhaseRecovery.Orbit
#print axioms PhaseRecovery.Orbit.ae_orbit
