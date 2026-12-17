import Pilot.PhaseRecovery.Observable

open Finset
namespace PhaseRecovery
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Mixed sum multiplicity. -/
def R (X Z : Finset G) (j : G) : ℕ := (X.filter fun x => j-x ∈ Z).card

theorem R_as_filter (X Z : Finset G) (j : G) :
    ((X ×ˢ Z).filter fun p => p.1+p.2=j).card = R X Z j := by
  unfold R
  refine card_bij' (fun p _ => p.1) (fun a _ => (a,j-a)) ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    change a+b=j at he
    change a ∈ X.filter (fun x => j-x ∈ Z)
    exact mem_filter.mpr ⟨ha,by rw [← he]; simpa using hb⟩
  · intro a ha
    exact mem_filter.mpr ⟨mem_product.mpr (mem_filter.mp ha), by simp⟩
  · rintro ⟨a,b⟩ hp
    have he : a+b=j := (mem_filter.mp hp).2
    change (a,j-a)=(a,b)
    rw [← he]; simp
  · intro a ha; rfl

theorem mixed_sum_row (X Z : Finset G) (x : G) :
    (∑ z ∈ Z, R X Z (x+z)) = ∑ a ∈ X, C Z (a-x) := by
  simp only [R,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have he (z : G) : x+z-a = z + -(a-x) := by abel
  simp only [he,← card_filter]
  exact (Switch.mixed_neg Z Z (a-x)).symm

theorem mixed_sum_energy (X Z : Finset G) (hc : C X = C Z) :
    (∑ x ∈ X, ∑ z ∈ Z, R X Z (x+z)) + X.card = E X + 2*X.card^2 := by
  simp only [mixed_sum_row,← hc]
  have h := Switch.pair_energy X
  have e (x : G) : (∑ y ∈ X, ∑ a ∈ X, ∑ b ∈ X, if a+b=x+y then 1 else (0:ℕ)) =
      ∑ a ∈ X, C X (a-x) := by
    rw [sum_comm]; exact sum_congr rfl fun a _ => Switch.pair_row X x a
  simp only [e] at h
  exact h

theorem mixed_singleton_cost {X Z : Finset G} {x z : G} (hx : x ∈ X) (hz : z ∈ Z) :
    (R X Z (x+z)-2)+2 ≤ R X Z (x+z) + (if x=z then 1 else 0) +
      (if x ∈ X \ Z then 1 else 0) + (if z ∈ Z \ X then 1 else 0) := by
  let A := X.filter (fun a => x+z-a ∈ Z)
  have ha : x ∈ A := mem_filter.mpr ⟨hx,by simpa using hz⟩
  have hpos : 0 < R X Z (x+z) := card_pos.mpr ⟨x,ha⟩
  by_cases he : x=z
  · rw [if_pos he]; omega
  by_cases h₁ : x ∈ X \ Z
  · rw [if_pos h₁]; omega
  by_cases h₂ : z ∈ Z \ X
  · rw [if_pos h₂]; omega
  have hzx : z ∈ X := by by_contra h; exact h₂ (mem_sdiff.mpr ⟨hz,h⟩)
  have hxz : x ∈ Z := by by_contra h; exact h₁ (mem_sdiff.mpr ⟨hx,h⟩)
  have hb : z ∈ A := mem_filter.mpr ⟨hzx,by simpa using hxz⟩
  have htwo : 1 < R X Z (x+z) := one_lt_card.mpr ⟨x,ha,z,hb,he⟩
  omega

theorem mixed_sum_cost (X Z : Finset G) (hc : C X = C Z) :
    (∑ x ∈ X, ∑ z ∈ Z, (R X Z (x+z)-2)) ≤ E X + X.card*((X \ Z).card+(Z \ X).card) := by
  have h := sum_le_sum (s := X) fun x hx => sum_le_sum (s := Z) fun z hz =>
    mixed_singleton_cost hx hz
  simp only [sum_add_distrib] at h
  have hd : (∑ x ∈ X, ∑ z ∈ Z, if x=z then 1 else (0:ℕ)) ≤ X.card := by
    rw [card_eq_sum_ones (s := X)]
    refine sum_le_sum fun x _ => ?_
    rw [sum_ite_eq]; split <;> omega
  have hcount (A B : Finset G) : (∑ a ∈ A, if a ∈ A \ B then 1 else (0:ℕ)) = (A \ B).card := by
    rw [← card_filter]
    exact congrArg Finset.card (by ext a; simp only [mem_filter,mem_sdiff,← and_assoc,and_self])
  have h₁ : (∑ x ∈ X, ∑ _z ∈ Z, if x ∈ X \ Z then 1 else (0:ℕ)) = Z.card*(X \ Z).card := by
    rw [sum_comm,hcount,sum_const,Nat.nsmul_eq_mul]
  have h₂ : (∑ _x ∈ X, ∑ z ∈ Z, if z ∈ Z \ X then 1 else (0:ℕ)) = X.card*(Z \ X).card := by
    rw [hcount,sum_const,Nat.nsmul_eq_mul]
  have hE := mixed_sum_energy X Z hc
  rw [h₁,h₂,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,← same_size hc,
    show X.card*(X.card*2)=2*X.card^2 by ring] at h
  rw [mul_add]
  omega

theorem mixed_sum_excess_sq (X Z J : Finset G) (hc : C X = C Z) :
    (∑ j ∈ J, (R X Z j - 2)^2) ≤ E X + X.card*((X \ Z).card+(Z \ X).card) := by
  let A := X ×ˢ Z
  let f : G × G → G := fun p => p.1+p.2
  let S := J ∪ A.image f
  have hmap : ∀ p ∈ A, f p ∈ S := fun p hp => mem_union_right _ (mem_image_of_mem _ hp)
  have hmass : (∑ j ∈ S, R X Z j * (R X Z j - 2)) = ∑ p ∈ A, (R X Z (f p)-2) := by
    rw [← sum_fiberwise_of_maps_to hmap]
    refine sum_congr rfl fun j _ => ?_
    have e : (∑ p ∈ A.filter (fun p => f p = j), (R X Z (f p)-2)) =
        ∑ _p ∈ A.filter (fun p => f p = j), (R X Z j - 2) :=
      sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
    rw [e,sum_const,Nat.nsmul_eq_mul]
    unfold A f
    rw [R_as_filter]
  calc
    _ ≤ ∑ j ∈ S, (R X Z j - 2)^2 := sum_le_sum_of_subset subset_union_left
    _ ≤ ∑ j ∈ S, R X Z j * (R X Z j-2) := sum_le_sum fun j _ => by
      rw [sq]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = _ := hmass
    _ ≤ _ := by rw [show A = X ×ˢ Z from rfl,sum_product]; exact mixed_sum_cost X Z hc

theorem clip_square_bounds (X Z J : Finset G) (hc : C X = C Z) :
    (∑ d ∈ J, (if d=0 then 0 else C X d-1)^2) ≤ E X ∧
    (∑ j ∈ J, (R X Z j-2)^2) ≤ E X + X.card*(2*(X \ Z).card) := by
  constructor
  · have hh := Distance.diff_excess_sq X (J.erase 0) 0 (by simp)
    simp only [sub_zero] at hh
    have h : (∑ d ∈ J, (if d=0 then 0 else C X d-1)^2) = ∑ d ∈ J.erase 0, (C X d-1)^2 := by
      rw [← filter_ne',sum_filter]
      exact sum_congr rfl fun d _ => by by_cases hd : d=0 <;> simp [hd]
    rwa [h]
  · rw [two_mul]
    have h := mixed_sum_excess_sq X Z J hc
    rwa [card_sdiff_comm (same_size hc).symm] at h

end PhaseRecovery
#print axioms PhaseRecovery.clip_square_bounds
