import Pilot.PhaseRecovery.PairFormula

open Finset
namespace PhaseRecovery.Blocks

theorem diameter_bound (p k : ℕ) (hp : 0 < p) (hk : 0 < k) (b : Bool)
    (x y : ℤ) (hx : x ∈ exampleSet b p k) (hy : y ∈ exampleSet b p k) :
    |x-y| ≤ 853 * ((exampleSet b p k).card:ℤ)^9 := by
  obtain ⟨_,_,hc,hb⟩ := examples p k hp hk
  obtain ⟨h₁,h₂⟩ := hb b x hx
  obtain ⟨h₃,h₄⟩ := hb b y hy
  have hle : total p k ≤ (exampleSet b p k).card := by
    rw [hc,total,add_mul]
    nlinarith
  have hpos : 1 ≤ (exampleSet b p k).card := by unfold total at hle; omega
  have h₅ : (total p k:ℤ)^9 ≤ ((exampleSet b p k).card:ℤ)^9 := by exact_mod_cast Nat.pow_le_pow_left hle 9
  have h₆ : (1:ℤ) ≤ ((exampleSet b p k).card:ℤ)^9 := by exact_mod_cast Nat.one_le_pow 9 _ hpos
  rw [abs_le]
  omega

theorem family_50 (k : ℕ) (hk : 1 ≤ k) :
    ∃ X Y : Finset ℤ, X.card = 50*k ∧ Y.card = 50*k ∧ C X = C Y ∧ ¬ Congruent X Y ∧
      E X + 260*k = 2592*k^2 ∧ M X + 252954*k^2 = 1621476*k^3 + 11208*k ∧
      (∀ x ∈ X, ∀ y ∈ X, |x-y| ≤ 853*(X.card:ℤ)^9) ∧
      (∀ x ∈ Y, ∀ y ∈ Y, |x-y| ≤ 853*(Y.card:ℤ)^9) := by
  obtain ⟨h,hne,hc,_⟩ := examples 12 k (by decide) hk
  exact ⟨_,_,hc false,hc true,h,hne,E_50 k hk,M_50 k hk,
    fun x hx y hy => diameter_bound 12 k (by decide) hk false x y hx hy,
    fun x hx y hy => diameter_bound 12 k (by decide) hk true x y hx hy⟩

theorem family_47 (k : ℕ) (hk : 1 ≤ k) :
    ∃ X Y : Finset ℤ, X.card = 47*k ∧ Y.card = 47*k ∧ C X = C Y ∧ ¬ Congruent X Y ∧
      E X + 248*k = 2268*k^2 ∧ M X + 226890*k^2 = 1346544*k^3 + 10848*k ∧
      (∀ x ∈ X, ∀ y ∈ X, |x-y| ≤ 853*(X.card:ℤ)^9) ∧
      (∀ x ∈ Y, ∀ y ∈ Y, |x-y| ≤ 853*(Y.card:ℤ)^9) := by
  obtain ⟨h,hne,hc,_⟩ := examples 11 k (by decide) hk
  exact ⟨_,_,hc false,hc true,h,hne,E_47 k hk,M_47 k hk,
    fun x hx y hy => diameter_bound 11 k (by decide) hk false x y hx hy,
    fun x hx y hy => diameter_bound 11 k (by decide) hk true x y hx hy⟩

end PhaseRecovery.Blocks
#print axioms PhaseRecovery.Blocks.family_50
#print axioms PhaseRecovery.Blocks.family_47
