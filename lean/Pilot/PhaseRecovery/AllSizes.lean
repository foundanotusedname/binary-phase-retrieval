import Pilot.PhaseRecovery.CostPolynomial

open Finset Real Filter
namespace PhaseRecovery.LinearPool
variable {G : Type*} [AddCommGroup G] [LinearOrder G]

theorem six_upper (X : Finset G) : M X ≤ X.card^6 := by
  unfold M collisions
  refine (card_filter_le _ _).trans ?_
  simp only [triples,card_product]
  exact le_of_eq (by ring)

def smallCap (N : ℕ) :=
  let k := 2*N^6 + N^6
  k + (2*N*k + k^2 + N^6)

theorem small_budget (X : Finset G) (hx : X.Nonempty) (N : ℕ) (hn : X.card ≤ N) :
    freeBudget X ≤ smallCap N := by
  have hm := (six_upper X).trans (Nat.pow_le_pow_left hn 6)
  have he : E X ≤ N^6 := by
    refine le_trans ?_ ((nE_le_M X).trans hm)
    exact Nat.le_mul_of_pos_left _ (card_pos.mpr hx)
  have hh : H X ≤ N^6 := (min_le_left _ _).trans hm
  have hk : poolSlack X ≤ 2*N^6+N^6 := by
    refine (Nat.div_le_self _ _).trans ?_
    gcongr
  have hw : freeBudget X ≤ cap X.card (poolSlack X) (E X) := by
    unfold freeBudget budget
    split
    · exact min_le_left _ _
    · exact le_rfl
  refine hw.trans ?_
  unfold cap smallCap
  dsimp only
  exact Nat.add_le_add hk ((Nat.div_le_self _ _).trans (by gcongr))

theorem choices_all (a : ℝ) (ha : 0 < a) :
    ∃ d : ℕ, ∀ X : Finset G, X.Nonempty →
      (M X:ℝ) ≤ a*(X.card:ℝ)^(5/2:ℝ)*√(log X.card) →
        2^freeBudget X ≤ (supp X).card^d := by
  obtain ⟨d,hd⟩ := choices_polynomial (G := G) a ha
  obtain ⟨N,hN⟩ := eventually_atTop.1 hd
  refine ⟨max d (smallCap N),?_⟩
  intro X hx hm
  have hn := input_count X
  have hpos := (card_pos.mpr hx).trans_le hn
  by_cases h : N ≤ X.card
  · exact (hN X.card h X rfl hm).trans ((Nat.pow_le_pow_left hn d).trans
      (Nat.pow_le_pow_right hpos (le_max_left _ _)))
  by_cases hs : 2 ≤ (supp X).card
  · exact (Nat.pow_le_pow_left hs _).trans (Nat.pow_le_pow_right hpos
      ((small_budget X hx N (by omega)).trans (le_max_right _ _)))
  have hc : X.card = 1 := by have := card_pos.mpr hx; omega
  have hz : poolSlack X = 0 := by simp [poolSlack,hc]
  have hb : freeBudget X = 0 := by simp [freeBudget,hz,hc,budget,cap]
  rw [hb,pow_zero,show (supp X).card = 1 by omega,one_pow]

theorem polynomial_all_sizes (a : ℝ) (ha : 0 < a) :
    ∃ P : Polynomial ℕ, ∀ X : Finset G, X.Nonempty →
      (M X:ℝ) ≤ a*(X.card:ℝ)^(5/2:ℝ)*√(log X.card) → ∀ flag records,
      (∀ i ∈ supp X, records i = C X i) →
      let D := fromTable flag (supp X) records
      (∀ Z ∈ D, C X = C Z) ∧ (∀ Z : Finset G, C X = C Z → ∃! Y, Y ∈ D ∧ related flag Z Y) ∧
      totalWork flag (supp X) records ≤ P.eval (supp X).card := by
  obtain ⟨d,hd⟩ := choices_all (G := G) a ha
  refine ⟨workPolynomial d,?_⟩
  intro X hx hm flag records hr
  obtain ⟨hs,hc,_⟩ := fromTable_16B flag X hx records hr
  refine ⟨hs,hc,?_⟩
  rw [eval_workPolynomial]
  exact (work_le flag X hx records hr).trans (totalCap_mono _ (hd X hx hm))

end PhaseRecovery.LinearPool
#print axioms PhaseRecovery.LinearPool.choices_all
#print axioms PhaseRecovery.LinearPool.polynomial_all_sizes
