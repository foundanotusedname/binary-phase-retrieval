import Pilot.PhaseRecovery.SmythProof
import Pilot.PhaseRecovery.Remainder

open Filter Finset Real Asymptotics
noncomputable section
namespace PhaseRecovery.Laurent

theorem sparse_five_eventual (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℝ, ∀ (X : Finset ℤ), N ≤ (X.card:ℝ) → ∀ (ι : Type) (I : Finset ι) (P : ι → Poly),
      binary X = ∏ i ∈ I, P i → (∀ i ∈ I, Nonreciprocal (P i)) →
      ((∀ i ∈ I, (keys 3 (P i)).card ≤ 5) → (12-ε)*(X.card:ℝ)^3 ≤ M X) ∧
      ((∀ i ∈ I, (P i).support.card ≤ 5) → (1/2:ℝ)*(X.card:ℝ)^((3:ℝ)+1/60) ≤ M X) := by
  obtain ⟨θ,hθ,hr⟩ := exists_plastic
  exact cor_smyth_eventual θ hθ hr (smyth_lower θ hθ hr) ε hε

theorem sparse_five {ι : Type*} (θ : ℝ) (hθ : 1 < θ) (hroot : θ^3 = θ+1)
    (X : Finset ℤ) (hx : X.Nonempty) (I : Finset ι) (P : ι → Poly)
    (hz : binary X = ∏ i ∈ I, P i) (hp : ∀ i ∈ I, Nonreciprocal (P i))
    (hs : ∀ i ∈ I, (P i).support.card ≤ 5) :
    bZero θ < 173/60 ∧ (X.card:ℝ)^((3:ℝ)+(3-bZero θ)/7) -
      (6*(X.card:ℝ)^3 - 9*(X.card:ℝ)^2 + 4*X.card) ≤ M X :=
  cor_smyth_sparse θ hθ hroot (smyth_lower θ hθ hroot) X hx I P hz hp hs

theorem mod_five {ι : Type*} (θ : ℝ) (hθ : 1 < θ) (hr : θ^3=θ+1)
    (X : Finset ℤ) (hx : X.Nonempty) (I : Finset ι) (P : ι → Poly)
    (hz : binary X = ∏ i ∈ I, P i) (hp : ∀ i ∈ I, Nonreciprocal (P i))
    (hs : ∀ i ∈ I, (keys 3 (P i)).card ≤ 5) :
    12*(X.card:ℝ)^3-306*((X.card:ℝ)^2+(X.card:ℝ)^(betaZero θ)*
      (1+6*(Real.log X.card/(2*Real.log θ)))) ≤ M X :=
  cor_smyth_mod θ hθ (smyth_lower θ hθ hr) X hx I P hz hp hs

theorem remainder_five {α : Type*} {l : Filter α} (θ : ℝ) (hθ : 1 < θ)
    (hr : θ^3 = θ+1)
    (X : α → Finset ℤ) (H : α → Poly) (hn : Tendsto (fun i => (X i).card) l atTop)
    (hh : ∀ i, H i ≠ 0) (hu : (fun i => wt (H i)) =o[l] (fun i => ((X i).card:ℝ)))
    (hm : (fun i => wt (H i)^3*M (X i)) =o[l] (fun i => ((X i).card:ℝ)^3))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ (D : Poly) (ι : Type) (I : Finset ι) (P : ι → Poly), binary (X i) = D*∏ j ∈ I, P j →
      (∀ j ∈ I, Nonreciprocal (P j)) → (∀ j ∈ I, (P j).support.card ≤ 5) →
      (1-ε)*(12:ℝ)^((-8:ℝ)/3)*((X i).card:ℝ)^((3-bZero θ)/3)/wt (H i)^7 ≤ ((H i*D).support.card:ℝ) :=
  eventual_remainder θ hθ (smyth_lower θ hθ hr) X H hn hh hu hm ε hε

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.sparse_five_eventual
#print axioms PhaseRecovery.Laurent.mod_five
#print axioms PhaseRecovery.Laurent.remainder_five
