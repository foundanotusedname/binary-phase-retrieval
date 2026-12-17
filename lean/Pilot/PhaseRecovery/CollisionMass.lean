import Pilot.PhaseRecovery.Binary
import Pilot.PhaseRecovery.PairCollisions

open Finset
noncomputable section
namespace PhaseRecovery.Laurent
open NegativeMoment (coeff)

theorem fibre_bound {α : Type*} (S : Finset α) (f : α → ℤ) (u : ℤ → ℕ)
    (hu : ∀ j, u j = (S.filter fun x => f x = j).card) (t : ℕ) (p : ℤ)
    (hp : ∀ c : ℕ, 0 < c → c ≤ t → ¬ p ∣ (c:ℤ)) (B : Poly) (hB : ∀ i, B i = u i) :
    (S.card:ℝ) ≤ t * mass (mark p) B + ↑(∑ x ∈ S, (u (f x) - t)) := by
  have hk : ∀ x ∈ S, f x ∈ B.support := by
    intro x hx
    rw [Finsupp.mem_support_iff,hB,Nat.cast_ne_zero,← Nat.pos_iff_ne_zero,hu,card_pos]
    exact ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  rw [card_eq_sum_card_fiberwise hk,← sum_fiberwise_of_maps_to hk (fun x => u (f x) - t),
    mass,Nat.cast_sum,Nat.cast_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hj' : 0 < u j := by
    rw [Finsupp.mem_support_iff,hB,Nat.cast_ne_zero] at hj
    exact Nat.pos_of_ne_zero hj
  have hs : (∑ x ∈ S.filter (fun x => f x = j), (u (f x) - t)) = u j * (u j - t) := by
    calc
      _ = ∑ _x ∈ S.filter (fun x => f x = j), (u j - t) :=
        sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
      _ = _ := by rw [sum_const,Nat.nsmul_eq_mul,← hu]
  rw [hs,← hu,hB]
  by_cases h : u j ≤ t
  · rw [mark,if_neg (hp _ hj' h),mul_one]
    exact le_add_of_le_of_nonneg (by exact_mod_cast h) (by positivity)
  · refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (mark_nonneg _ _)) ?_
    exact_mod_cast Nat.le_mul_of_pos_right (u j) (by omega : 0 < u j - t)

theorem pair_rows (X : Finset ℤ) :
    (∑ p ∈ X ×ˢ X, (R X X (p.1+p.2) - 2)) ≤ E X := by
  rw [← pairCollisions_eq_E,pairCollisions,card_filter,sum_product (s := X ×ˢ X) (t := X ×ˢ X)]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have h := pairCollision_row hx hy
  have h' := pairOrbit_card p.1 p.2
  rw [← R_as_filter,card_filter,sum_product,sum_product]
  dsimp only
  omega

theorem triple_rows (X : Finset ℤ) : (∑ p ∈ triples X, (coeff X (ts p) - 6)) ≤ M X := by
  rw [M,collisions,card_filter,sum_product]
  refine sum_le_sum fun p _ => ?_
  have ho : (orbit3 p).card ≤ 6 := by
    rcases p with ⟨a,b,c⟩
    simp only [orbit3,card_insert_eq_ite,card_singleton]
    split_ifs <;> omega
  have h := card_le_card (show ((triples X).filter fun q => ts q = ts p) ⊆
      orbit3 p ∪ ((triples X).filter fun q => ts p = ts q ∧ q ∉ orbit3 p) from by
    intro q hq
    obtain ⟨hq,he⟩ := mem_filter.mp hq
    by_cases he' : q ∈ orbit3 p
    · exact mem_union_left _ he'
    · exact mem_union_right _ (mem_filter.mpr ⟨hq,he.symm,he'⟩))
  have h' := h.trans (card_union_le _ _)
  rw [← card_filter,coeff]
  dsimp only
  omega

theorem square_lower (X : Finset ℤ) : (X.card:ℝ)^2 ≤ 2*mass (mark 4) (binary X^2) + E X := by
  have h := fibre_bound (X ×ˢ X) (fun p => p.1+p.2) (R X X) (fun _ => (R_as_filter _ _ _).symm)
    2 4 (by intros; omega) _ (binary_square X)
  rw [card_product,← sq,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h.trans (add_le_add le_rfl (Nat.cast_le.mpr (pair_rows X)))

theorem cube_lower (X : Finset ℤ) : (X.card:ℝ)^3 ≤ 6*mass (mark 9) (binary X^3) + M X := by
  have h := fibre_bound (triples X) ts (coeff X) (fun _ => rfl) 6 9 (by intros; omega) _ (binary_cube X)
  rw [show (triples X).card = X.card^3 by simp [triples]; ring,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h.trans (add_le_add le_rfl (Nat.cast_le.mpr (triple_rows X)))

theorem theorem_B1 (X : Finset ℤ) (P Q : Poly) (hz : binary X = P*Q) :
    let r := mass (mark 2) P
    let s := mass (mark 2) Q
    (X.card:ℝ)^2 - E X ≤ r*s*(r+s) := by
  have h := square_lower X
  rw [hz] at h
  exact (sub_le_iff_le_add.mpr h).trans (square_product P Q)

theorem binary_factors {ι : Type*} (X : Finset ℤ) (I : Finset ι) (P : ι → Poly)
    (hz : binary X = ∏ i ∈ I, P i) (hx : X.Nonempty) (p : ℤ) (hp : ¬ p ∣ 1) :
    ∀ i ∈ I, 0 < (keys p (P i)).card := by
  classical
  intro i hi
  have h := mark_mass_mul p (P i) (∏ j ∈ I.erase i, P j)
  rw [mul_prod_erase I P hi,← hz,binary_mass X p hp,mark_eq p (P i)] at h
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,zero_mul] at h
  exact (not_le_of_gt (Nat.cast_pos.mpr (card_pos.mpr hx))) h

theorem theorem_B3 {ι : Type*} (X : Finset ℤ) (I : Finset ι) (P : ι → Poly)
    (hz : binary X = ∏ i ∈ I, P i) (hx : X.Nonempty) :
    (X.card:ℝ)^3 - M X ≤ 6*count9 I P ∧
    (X.card:ℝ)*(X.card-1:ℝ)*(X.card-2:ℝ)-M X ≤ 6*count9 I P ∧
    18*((X.card:ℝ)^3-17*((X.card:ℝ)^2 + count9 I P)) ≤ tripleEnergy X := by
  have hk := theorem_B3_product _ I P hz (binary_factors X I P hz hx 3 (by norm_num))
  rw [← mark_eq] at hk
  have h : (X.card:ℝ)^3 - M X ≤ 6*count9 I P := by linarith only [hk,cube_lower X]
  have h1 : (1:ℝ) ≤ X.card := by exact_mod_cast card_pos.mpr hx
  refine ⟨h,?_,by linarith only [hk,mass18 X]⟩
  nlinarith only [h,h1,sq_nonneg ((X.card:ℝ)-1)]

theorem large_coeff_sq (X : Finset ℤ) :
    (∑ j ∈ NegativeMoment.keys X, if 6 < coeff X j then (coeff X j:ℝ)^2 else 0) ≤ 7*M X := by
  have hm : ∀ x ∈ triples X, ts x ∈ NegativeMoment.keys X :=
    fun x hx => mem_image.mpr ⟨x,hx,rfl⟩
  have h := triple_rows X
  rw [← sum_fiberwise_of_maps_to hm] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num : (0:ℝ) ≤ 7))
  rw [Nat.cast_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  have he : (∑ x ∈ (triples X).filter (fun p => ts p = j), (coeff X (ts x) - 6)) =
      coeff X j * (coeff X j - 6) := by
    calc
      _ = ∑ _x ∈ (triples X).filter (fun p => ts p = j), (coeff X j - 6) :=
        sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
      _ = _ := by rw [sum_const,Nat.nsmul_eq_mul]; rfl
  rw [he]
  split
  next h6 =>
    have h7 : (7:ℝ) ≤ coeff X j := by exact_mod_cast h6
    rw [Nat.cast_mul,Nat.cast_sub h6.le,Nat.cast_ofNat]
    nlinarith only [h7,sq_nonneg ((coeff X j:ℝ)-7)]
  next => positivity

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.theorem_B1
#print axioms PhaseRecovery.Laurent.theorem_B3
#print axioms PhaseRecovery.Laurent.large_coeff_sq
