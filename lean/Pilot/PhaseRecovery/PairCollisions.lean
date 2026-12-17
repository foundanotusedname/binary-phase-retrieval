import Pilot.PhaseRecovery.Observable

open Finset
namespace PhaseRecovery
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Unordered agreement for two ordered pairs, including the diagonal. -/
def pairOrbit (x y : G) : Finset (G × G) := {(x,y),(y,x)}

def pairCollisions (X : Finset G) : Finset ((G × G) × G × G) :=
  ((X ×ˢ X) ×ˢ (X ×ˢ X)).filter fun p =>
    p.2.1 + p.2.2 = p.1.1 + p.1.2 ∧ p.2 ∉ pairOrbit p.1.1 p.1.2

omit [AddCommGroup G] in
theorem pairOrbit_card (x y : G) : (pairOrbit x y).card + (if x=y then 1 else 0) = 2 := by
  by_cases h : x=y
  · simp [pairOrbit,h]
  · simp [pairOrbit,h]

omit [AddCommGroup G] in
theorem pairOrbit_sum (X : Finset G) :
    (∑ x ∈ X, ∑ y ∈ X, (pairOrbit x y).card) + X.card = 2 * X.card^2 := by
  have h (x : G) (hx : x ∈ X) : (∑ y ∈ X, (pairOrbit x y).card) + 1 = X.card * 2 := by
    have he := sum_congr (s₁ := X) rfl (fun y _ => pairOrbit_card x y)
    rw [sum_add_distrib,sum_ite_eq,if_pos hx,sum_const,Nat.nsmul_eq_mul] at he
    exact he
  have he := sum_congr (s₁ := X) rfl h
  rw [sum_add_distrib,← card_eq_sum_ones,sum_const,Nat.nsmul_eq_mul] at he
  exact he.trans (by ring)

theorem pairCollision_row {X : Finset G} {x y : G} (hx : x ∈ X) (hy : y ∈ X) :
    (∑ a ∈ X, ∑ b ∈ X, if a+b=x+y ∧ (a,b) ∉ pairOrbit x y then 1 else (0:ℕ)) +
      (pairOrbit x y).card = ∑ a ∈ X, ∑ b ∈ X, if a+b=x+y then 1 else (0:ℕ) := by
  have he : ((X ×ˢ X).filter fun p => p ∈ pairOrbit x y) = pairOrbit x y := by
    ext p
    rw [mem_filter]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    simp only [pairOrbit,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact mem_product.mpr ⟨hx,hy⟩
    · exact mem_product.mpr ⟨hy,hx⟩
  have hc := congrArg Finset.card he
  rw [card_filter,sum_product] at hc
  rw [← hc,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases hp : (a,b) ∈ pairOrbit x y
  · have hsum : a+b=x+y := by
      simp only [pairOrbit,mem_insert,mem_singleton,Prod.mk.injEq] at hp
      rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | rfl | exact add_comm _ _
    simp only [hp,hsum,not_true_eq_false,and_false,if_false,if_true,zero_add]
  · simp only [hp,not_false_eq_true,and_true,if_false,add_zero]

theorem pairCollisions_eq_E (X : Finset G) : (pairCollisions X).card = E X := by
  have h := sum_congr (s₁ := X) rfl (fun _ hx => sum_congr (s₁ := X) rfl
    (fun _ hy => pairCollision_row hx hy))
  simp only [sum_add_distrib] at h
  have ht := Switch.pair_energy X
  have hp := pairOrbit_sum X
  rw [pairCollisions,card_filter]
  simp only [sum_product]
  omega

end PhaseRecovery
#print axioms PhaseRecovery.pairCollisions_eq_E
