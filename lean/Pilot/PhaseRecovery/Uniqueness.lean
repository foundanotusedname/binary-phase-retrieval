import Pilot.PhaseRecovery.Alignment
import Pilot.PhaseRecovery.Distance

open Finset
namespace PhaseRecovery

/-- The two estimates in (L2) force a contradiction at the 15A threshold.
All comparisons are exact integer comparisons. -/
theorem threshold_contradiction {n e m t : ℕ} (hn : 3 ≤ n) (ht : t ≤ n)
    (he : n*e ≤ m) (hm : 256^2*m^2 ≤ n^5)
    (h₁ : n*(n-1)*((n-2)*t) ≤ (n-2)*(2*m+e)+m*t)
    (h₂ : (n-4*t)^2 ≤ 4*t*e) : False := by
  have hp : 0 < n := by omega
  have he' : e ≤ m := (Nat.le_mul_of_pos_left e hp).trans he
  have hb : n^2*t ≤ 24*m := by
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      n * (n^2*t) = n*n*(n*t) := by ring
      _ ≤ n*(2*(n-1))*(3*(n-2)*t) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
      _ = 6*(n*(n-1)*((n-2)*t)) := by ring
      _ ≤ 6*((n-2)*(2*m+e)+m*t) := Nat.mul_le_mul_left _ h₁
      _ ≤ 6*(n*(3*m)+m*n) := Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul (Nat.sub_le _ _) (by omega)) (Nat.mul_le_mul_left m ht))
      _ = n * (24*m) := by ring
  have hm' : 256*m ≤ n^3 := by
    have hs : (256*m)^2 ≤ (n^3)^2 := by
      rw [mul_pow,← pow_mul]
      exact hm.trans (show n^5 ≤ n^5*n from Nat.le_mul_of_pos_right _ hp)
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) hs
  have ht' : 8*t ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n^2 from pow_pos hp _)
    calc
      n^2*(8*t) = 8*(n^2*t) := by ring
      _ ≤ 8*(24*m) := Nat.mul_le_mul_left _ hb
      _ ≤ n^3 := by omega
      _ = n^2*n := by ring
  have hlow : n^2 ≤ 16*t*e := by
    calc
      n^2 ≤ (2*(n-4*t))^2 := Nat.pow_le_pow_left (by omega) _
      _ = 4*(n-4*t)^2 := by ring
      _ ≤ 4*(4*t*e) := Nat.mul_le_mul_left _ h₂
      _ = 16*t*e := by ring
  have hh : n^5 ≤ 384*m^2 := by
    calc
      n^5 = n^3*n^2 := by ring
      _ ≤ n^3*(16*t*e) := Nat.mul_le_mul_left _ hlow
      _ = 16*((n^2*t)*(n*e)) := by ring
      _ ≤ 16*((24*m)*m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hb he)
      _ = 384*m^2 := by ring
  have hp' : 0 < n^5 := pow_pos hp _
  omega

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem small_congruent (X Z : Finset G) (hc : C X = C Z) (hn : X.card ≤ 2) :
    Congruent X Z := by
  have he := same_size hc
  have matchPair (a b : G) (ha : a ∈ X) (hb : b ∈ X) (hx : X = {a,b}) :
      Congruent X Z := by
    have hd := pair_diff ha hb
    rw [same_supp hc,supp] at hd
    obtain ⟨⟨u,v⟩,huv,hd⟩ := mem_image.mp hd
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    change v-u = b-a at hd
    let Y := Z.image (fun x => a-u+x)
    have hs : X ⊆ Y := by
      rw [hx]
      refine insert_subset (mem_image.mpr ⟨u,hu,by abel⟩) (singleton_subset_iff.mpr ?_)
      apply mem_image.mpr
      exact ⟨v,hv,by calc
        a-u+v = a+(v-u) := by abel
        _ = b := by rw [hd]; abel⟩
    exact ⟨a-u,.inl (eq_of_subset_of_card_le hs (card_image_le.trans he.ge))⟩
  rcases X.eq_empty_or_nonempty with hx|⟨a,ha⟩
  · have hz : Z = ∅ := card_eq_zero.mp (he.symm.trans (card_eq_zero.mpr hx))
    exact ⟨0,.inl (by simp [hx,hz])⟩
  rcases (X.erase a).eq_empty_or_nonempty with hx|⟨b,hb⟩
  · apply matchPair a a ha ha
    rw [insert_eq_of_mem (mem_singleton_self a)]
    simpa [hx] using (insert_erase ha).symm
  · obtain ⟨hne,hb⟩ := mem_erase.mp hb
    apply matchPair a b ha hb
    symm
    apply eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
    simpa [hne.symm] using hn

theorem three_anchor_alignment (X Z : Finset G) (hc : C X = C Z) :
    ∃ Y, Rep Z Y ∧ (∀ A, Rep Z A → (X \ Y).card ≤ (X \ A).card) ∧
      (X \ Y).card * (X.card*(X.card-1)*(X.card-2) - M X) ≤
        (X.card-2)*(2*M X+E X) := by
  obtain ⟨Y,hy,ht⟩ := minimum_rep X Z
  refine ⟨Y,hy,ht,?_⟩
  have h := alignment_two X Z hc _ ht
  rw [← M_congr hc,← mul_assoc (X.card*(X.card-1))] at h
  rw [mul_comm,Nat.sub_mul,Nat.sub_le_iff_le_add]
  exact h

/-- Theorem 15A, uniqueness for the complete directed difference table.
The expression on the left is the square of 256 M. -/
theorem uniqueness_15A (X Z : Finset G) (hc : C X = C Z)
    (hm : 256^2 * M X ^ 2 ≤ X.card ^ 5) : Congruent X Z := by
  by_cases hn : X.card ≤ 2
  · exact small_congruent X Z hc hn
  obtain ⟨Y,hy,ht⟩ := minimum_rep X Z
  by_contra h
  have hxy : X ≠ Y := fun e => h (e.symm ▸ hy : Congruent X Z)
  have hd := local_distance X Y (hc.trans (rep_C hy).symm) hxy
  have ha := alignment_two X Z hc _ ht
  rw [← M_congr hc] at ha
  exact threshold_contradiction (by omega) (card_le_card sdiff_subset)
    (nE_le_M X) hm ha hd

end PhaseRecovery
#print axioms PhaseRecovery.three_anchor_alignment
#print axioms PhaseRecovery.uniqueness_15A
