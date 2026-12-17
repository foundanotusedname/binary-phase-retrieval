import Pilot.PhaseRecovery.LinearPool

open Finset
namespace PhaseRecovery.LinearPool
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def fresh (X V : Finset G) (d : G) : ℕ := if d ≠ 0 ∧ C X d < C V d then 1 else 0

theorem fresh_pair (X V : Finset G) (hx : X ⊆ V) {x y : G}
    (hu : x ∈ X \ forced V (C X)) (hy : y ∈ X) (hne : y ≠ x) : fresh X V (y-x) = 1 := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hu
  have hd := sub_ne_zero.mpr hne
  have hp : y-x ∈ supp V := mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx ha,hx hy⟩,rfl⟩
  have he : C X (y-x) ≠ C V (y-x) := fun h => hb (mem_filter.mpr
    ⟨hx ha,y-x,hp,hd,h.symm,by simpa using hx hy⟩)
  exact if_pos ⟨hd,lt_of_le_of_ne (mono X V hx _) he⟩

theorem fresh_lower (X V : Finset G) (hx : X ⊆ V) :
    (X \ forced V (C X)).card*(X.card-1) ≤ ∑ d ∈ supp X, C X d * fresh X V d := by
  rw [← sum_over_differences,sum_product]
  calc
    _ = ∑ _x ∈ X \ forced V (C X), (X.card-1) := by rw [sum_const,Nat.nsmul_eq_mul]
    _ ≤ ∑ x ∈ X \ forced V (C X), ∑ y ∈ X, fresh X V (y-x) := by
      refine sum_le_sum fun x hu => ?_
      have he : (∑ y ∈ X.erase x, fresh X V (y-x)) = X.card - 1 := by
        rw [sum_congr rfl (fun y hy => fresh_pair X V hx hu (mem_erase.mp hy).2 (mem_erase.mp hy).1),
          sum_const,Nat.nsmul_eq_mul,mul_one,card_erase_of_mem (mem_sdiff.mp hu).1]
      exact he.ge.trans (sum_le_sum_of_subset (erase_subset x X))
    _ ≤ _ := sum_le_sum_of_subset sdiff_subset

theorem mass (X : Finset G) : ∑ d ∈ supp X, C X d = X.card^2 := by
  simpa only [mul_one,sum_const,Nat.nsmul_eq_mul,card_product,sq] using
    (sum_over_differences X (fun _ => 1)).symm

theorem fresh_charge (X V : Finset G) (hx : X ⊆ V) (d : G) :
    C X d*fresh X V d + C X d ≤ C V d + C X d * (if d=0 then 0 else C X d-1) := by
  have hl := mono X V hx d
  unfold fresh
  split
  · rename_i h
    rw [if_neg h.1,mul_one]
    by_cases hh : 2 ≤ C X d
    · have hi := Nat.mul_le_mul_left (C X d) (show 1 ≤ C X d - 1 by omega)
      rw [mul_one] at hi
      omega
    omega
  · rw [mul_zero]; omega

theorem excess_bound (X V : Finset G) (hx : X ⊆ V) :
    (X \ forced V (C X)).card*(X.card-1) + X.card^2 ≤ V.card^2 + E X := by
  have hs : supp X ⊆ supp V := by
    intro d hd
    exact diff_mem_iff.mpr ((diff_mem_iff.mp hd).trans_le (mono X V hx d))
  have hh := sum_le_sum (s := supp X) fun d _ => fresh_charge X V hx d
  rw [sum_add_distrib,sum_add_distrib,mass X,← E_table] at hh
  have hv : ∑ d ∈ supp X, C V d ≤ V.card^2 := (sum_le_sum_of_subset hs).trans_eq (mass V)
  exact (Nat.add_le_add_right (fresh_lower X V hx) _).trans (hh.trans (Nat.add_le_add_right hv _))

def cap (n k e : ℕ) : ℕ := k + (2*n*k+k^2+e)/(n-1)

theorem unknown_bound (X V : Finset G) (hx : X ⊆ V) (hn : 2 ≤ X.card) (k : ℕ)
    (hk : V.card ≤ X.card+k) : (V \ forced V (C X)).card ≤ cap X.card k (E X) := by
  have hh := excess_bound X V hx
  have hp := Nat.pow_le_pow_left hk 2
  have ht : (X \ forced V (C X)).card ≤ (2*X.card*k+k^2+E X)/(X.card-1) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < X.card-1)).mpr
    nlinarith only [hh,hp]
  have hs := forced_sub X V hx
  have hl := card_le_card hs
  have hcard (A B : Finset G) (hb : B ⊆ A) : (A \ B).card + B.card = A.card := by
    have hd : Disjoint (A \ B) B := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'
    have he : A \ B ∪ B = A := by
      ext x
      simp only [mem_union,mem_sdiff]
      by_cases h : x ∈ B
      · simp [h,hb h]
      · simp [h]
    rw [← card_union_of_disjoint hd,he]
  have h1 := hcard X _ hs
  have h2 := hcard V _ (hs.trans hx)
  unfold cap
  omega
end PhaseRecovery.LinearPool
#print axioms PhaseRecovery.LinearPool.unknown_bound
