import Pilot.PhaseRecovery.Lattice
import Pilot.PhaseRecovery.BlockLimit
import Pilot.PhaseRecovery.CyclicExponent
import Pilot.PhaseRecovery.Scan

open Real Finset
namespace PhaseRecovery

theorem lattice_strict {d : ℕ} (hd : 0 < d) (X Z : Finset (Fin d → ℤ))
    (he : C X = C Z) (hne : ¬ Congruent X Z) :
    (X.card:ℝ)^(5/2:ℝ) * max (1/256:ℝ) (1/10000 * √(log X.card)) < M X := by
  rcases le_total (1/256:ℝ) (1/10000 * √(log X.card)) with h|h
  · rw [max_eq_right h]
    refine lt_of_eq_of_lt ?_ (theorem_16A hd X Z he hne)
    ring
  · rw [max_eq_left h]
    exact lt_of_not_ge fun hm => hne (uniqueness_real X Z he (by linarith))

theorem lattice_unique {d : ℕ} (hd : 0 < d) (X Z : Finset (Fin d → ℤ))
    (he : C X = C Z)
    (hm : (M X:ℝ) ≤ (X.card:ℝ)^(5/2:ℝ) * max (1/256:ℝ) (1/10000 * √(log X.card))) :
    Congruent X Z := by
  by_contra h
  exact (not_le_of_gt (lattice_strict hd X Z he h)) hm

/-- Exponents for uniqueness alone. This set supplies obstructions to the
stronger algorithmic guarantee. -/
def uniqueExponents (G : Type*) [AddCommGroup G] [DecidableEq G] : Set ℝ :=
  {ξ | ∃ c : ℝ, 0 < c ∧ ∀ X Z : Finset G, X.Nonempty → C X = C Z →
    (M X : ℝ) ≤ c * (X.card:ℝ)^ξ → Congruent X Z}

theorem unique_five_halves (G : Type*) [AddCommGroup G] [DecidableEq G] :
    (5/2:ℝ) ∈ uniqueExponents G := by
  refine ⟨1/256,by norm_num,fun X Z _ he hm => ?_⟩
  exact uniqueness_real X Z he (by linarith)

theorem unique_dimension {d : ℕ} (hd : 0 < d) : uniqueExponents (Fin d → ℤ) = uniqueExponents ℤ := by
  ext ξ
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,fun X Z hx he hm => ?_⟩
    apply (Encoding.dimension_iff hd (fun n _ a => 0 < n ∧ (a:ℝ) ≤ c*(n:ℝ)^ξ)).mp _ X Z
      ⟨card_pos.mpr hx,hm⟩ he
    exact fun A B hh hab => h A B (card_pos.mp hh.1) hab hh.2
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,fun X Z hx he hm => ?_⟩
    apply (Encoding.dimension_iff hd (fun n _ a => 0 < n ∧ (a:ℝ) ≤ c*(n:ℝ)^ξ)).mpr _ X Z
      ⟨card_pos.mpr hx,hm⟩ he
    exact fun A B hh hab => h A B (card_pos.mp hh.1) hab hh.2

theorem unique_upper : (3:ℝ) ∈ upperBounds (uniqueExponents ℤ) := by
  rintro ξ ⟨c,hc,h⟩
  by_contra! he
  obtain ⟨X,Z,hx,hC,hne,hm⟩ := Blocks.cubic_obstruction ξ c he hc 1
  exact hne (h X Z (card_pos.mp hx) hC hm.le)

theorem unique_supremum {d : ℕ} (hd : 0 < d) :
    5/2 ≤ sSup (uniqueExponents ℤ) ∧ sSup (uniqueExponents ℤ) = sSup (uniqueExponents (Fin d → ℤ)) ∧
    sSup (uniqueExponents (Fin d → ℤ)) ≤ 3 := by
  rw [unique_dimension hd]
  exact ⟨le_csSup ⟨3,unique_upper⟩ (unique_five_halves ℤ),rfl,
    csSup_le ⟨_,unique_five_halves ℤ⟩ unique_upper⟩

/-- A recovery guarantee uniform over the cyclic order, with an explicit
scan cost and a single procedure at every exponent up to five halves. -/
def cyclicScanExponents : Set ℝ := {ξ | ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, 0 < p →
  ∀ X : Finset (ZMod p), X.Nonempty → (M X:ℝ) ≤ c*(X.card:ℝ)^ξ →
    (∀ Z : Finset (ZMod p), C X = C Z → Congruent X Z) ∧
    (Scan.run (supp X) (C X)).2 ≤ 256*((supp X).card+1)^6 ∧
    (Scan.run (supp X) (C X)).1.Nonempty ∧
    (∀ i ∈ (Scan.run (supp X) (C X)).1, C X = C (Scan.trial (supp X) (C X) i).1 ∧
      Congruent X (Scan.trial (supp X) (C X) i).1)}

theorem cyclic_scan_eq : cyclicScanExponents = Set.Iic (5/2:ℝ) := by
  ext ξ
  constructor
  · rintro ⟨c,hc,h⟩
    exact (cyclic_exponent_iff ξ).mp ⟨c,hc,fun p hp X Z hx he hm => (h p hp X hx hm).1 Z he⟩
  · intro hξ
    refine ⟨1/256,by norm_num,fun p _ X hx he => ?_⟩
    have hn : (1:ℝ) ≤ X.card := by exact_mod_cast (show 1 ≤ X.card from card_pos.mpr hx)
    have hm := (real_threshold _ _).mp (he.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn (show ξ ≤ 5/2 from hξ)) (by norm_num)))
    exact ⟨fun Z heq => uniqueness_15A X Z heq hm,Scan.recovery_cost X hx hm⟩

theorem cyclic_scan_sup : sSup cyclicScanExponents = (5/2:ℝ) := by
  rw [cyclic_scan_eq,csSup_Iic]

end PhaseRecovery
#print axioms PhaseRecovery.lattice_strict
#print axioms PhaseRecovery.unique_supremum
#print axioms PhaseRecovery.cyclic_scan_sup
