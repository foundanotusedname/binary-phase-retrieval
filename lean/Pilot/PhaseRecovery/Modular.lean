import Pilot.PhaseRecovery.PowerWeight

open Finset
noncomputable section
namespace PhaseRecovery.Laurent

theorem mark_cases (p x : ℤ) : mark p x = 0 ∨ mark p x = 1 := by
  unfold mark; split <;> simp

theorem mark_lift {p q : ℤ} {f : ℤ → ℤ} (h : ∀ x, p ∣ x → q ∣ f x) (x : ℤ) :
    mark q (f x) ≤ mark p x := by
  by_cases hx : p ∣ x
  · simp [mark,hx,h x hx]
  · exact (mark_le _ _).trans_eq (if_neg hx).symm

theorem square_two (P : Poly) : mass (mark 2) (P^2) ≤ mass (mark 2) P := by
  have h := square_weight (mark_zero 2) (mark_add 2) (le_refl (0:ℝ)) (mark_zero 2)
    (mark_nonneg 2) (mark_add 2) (mark_mul 2) (fun _ => le_rfl)
    (fun x => by simp [mark]) (mark_lift (f := fun x => x^2) (fun x hx => by
      dsimp only; rw [sq]; exact dvd_mul_of_dvd_left hx _)) (mark_cases 2) P P.support
  simpa only [mono_sum,zero_mul,add_zero,mass] using h

theorem square_four (P : Poly) : mass (mark 4) (P^2) ≤ pairCount (mass (mark 2) P) := by
  have h := square_weight (mark_zero 4) (mark_add 4) (by norm_num : (0:ℝ) ≤ 1) (mark_zero 2)
    (mark_nonneg 2) (mark_add 2) (mark_mul 2) (fun _ => le_rfl)
    (fun x => by rw [one_mul]; exact mark_lift (f := fun t => 2*t) (fun t ht => show (2:ℤ)*2 ∣ 2*t from mul_dvd_mul (dvd_refl _) ht) x)
    (mark_lift (f := fun x => x^2) (fun x hx => by dsimp only; rw [sq]; exact mul_dvd_mul hx hx))
    (mark_cases 2) P P.support
  simpa only [mono_sum,one_mul,add_sub_cancel,mass] using h

theorem cube_three (P : Poly) : mass (mark 3) (P^3) ≤ mass (mark 3) P := by
  have h := cube_weight (mark_zero 3) (mark_add 3) (le_refl (0:ℝ)) (mark_zero 3)
    (mark_nonneg 3) (mark_add 3) (mark_mul 3) (fun _ => le_rfl) (mark_le 3 2)
    (fun x => by simp [mark]) (mark_lift (f := fun x => x^3) (fun x hx =>
      hx.trans (dvd_pow_self _ (by decide)))) (mark_cases 3) P P.support
  simpa only [mono_sum,charge,zero_mul,add_zero,mass] using h

theorem cube_nine (P : Poly) : mass (mark 9) (P^3) ≤ tripleCount (mass (mark 3) P) := by
  have h := cube_weight (mark_zero 9) (mark_add 9) (by norm_num : (0:ℝ) ≤ 1) (mark_zero 3)
    (mark_nonneg 3) (mark_add 3) (mark_mul 3) (fun _ => le_rfl) (mark_le 3 2)
    (fun x => by rw [one_mul]; exact mark_lift (f := fun t => 3*t) (fun t ht => show (3:ℤ)*3 ∣ 3*t from mul_dvd_mul (dvd_refl _) ht) x)
    (mark_lift (f := fun x => x^3) (fun x hx => by
      dsimp only; rw [pow_succ,sq]; exact dvd_mul_of_dvd_left (mul_dvd_mul hx hx) _))
    (mark_cases 3) P P.support
  simpa only [mono_sum,charge,one_mul,add_sub_cancel,mass] using h

theorem cross_bound (p : ℤ) (P Q : Poly) {a b A B : ℝ}
    (ha : mass (mark p) P ≤ a) (hA : mass (mark (p^2)) P ≤ A)
    (hb : mass (mark p) Q ≤ b) (hB : mass (mark (p^2)) Q ≤ B) (hle : a ≤ A) :
    mass (mark (p^2)) (P*Q) ≤ A*b+a*(B-b) := by
  have ha0 := (mass_nonneg (mark_nonneg _) _).trans ha
  have hsub : mass (mark p) Q ≤ mass (mark (p^2)) Q :=
    sum_le_sum fun _ _ => mark_mono (dvd_pow_self _ (by decide)) _
  refine (mass_cross p P Q).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_right hA (mass_nonneg (mark_nonneg _) _))
    (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hsub))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hle),mul_le_mul_of_nonneg_left hB ha0]

theorem pair_ge (P : Poly) : mass (mark 2) P ≤ pairCount (mass (mark 2) P) := by
  rw [mark_eq,pairCount]
  cases (keys 2 P).card with
  | zero => norm_num
  | succ n => push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem square_product (P Q : Poly) :
    let r := mass (mark 2) P
    let s := mass (mark 2) Q
    2 * mass (mark 4) ((P*Q)^2) ≤ r*s*(r+s) := by
  dsimp only
  rw [mul_pow]
  have h := cross_bound 2 (P^2) (Q^2) (square_two P) (square_four P) (square_two Q)
    (square_four Q) (pair_ge P)
  norm_num [pairCount] at h
  linarith only [h]

variable {ι : Type*}

def count9 (I : Finset ι) (P : ι → Poly) :=
  (∏ i ∈ I, mass (mark 3) (P i)) *
    (1 + (∑ i ∈ I, ((mass (mark 3) (P i))^2+3*mass (mark 3) (P i)-4))/6)

theorem count9_ge (I : Finset ι) (P : ι → Poly) (hp : ∀ i ∈ I, 1 ≤ mass (mark 3) (P i)) :
    (∏ i ∈ I, mass (mark 3) (P i)) ≤ count9 I P := by
  refine le_mul_of_one_le_right (prod_nonneg fun i _ => mass_nonneg (mark_nonneg _) _) ?_
  apply le_add_of_nonneg_right
  refine div_nonneg (sum_nonneg fun i hi => ?_) (by norm_num)
  nlinarith only [hp i hi, sq_nonneg (mass (mark 3) (P i)-1)]

theorem cube_product (I : Finset ι) (P : ι → Poly) (hp : ∀ i ∈ I, 1 ≤ mass (mark 3) (P i)) :
    mass (mark 3) ((∏ i ∈ I, P i)^3) ≤ (∏ i ∈ I, mass (mark 3) (P i)) ∧
    mass (mark 9) ((∏ i ∈ I, P i)^3) ≤ count9 I P := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [count9,mass_one (mark_zero _),mark_le]
  | @insert i I hi ih =>
    have hrest : ∀ j ∈ I, 1 ≤ mass (mark 3) (P j) := fun j hj => hp j (mem_insert_of_mem hj)
    obtain ⟨h3,h9⟩ := ih hrest
    rw [prod_insert hi,mul_comm (P i),mul_pow,prod_insert hi]
    constructor
    · refine (mark_mass_mul 3 _ _).trans ?_
      rw [mul_comm (mass (mark 3) (P i))]
      exact mul_le_mul h3 (cube_three _) (mass_nonneg (mark_nonneg _) _)
        (prod_nonneg fun j _ => mass_nonneg (mark_nonneg _) _)
    · refine (cross_bound 3 _ _ h3 h9 (cube_three (P i)) (cube_nine (P i)) (count9_ge I P hrest)).trans ?_
      unfold count9 tripleCount
      rw [prod_insert hi,sum_insert hi]
      exact le_of_eq (by ring)

theorem theorem_B3_product (Z : Poly) (I : Finset ι) (P : ι → Poly)
    (hz : Z = ∏ i ∈ I, P i) (hp : ∀ i ∈ I, 0 < (keys 3 (P i)).card) :
    ((keys 9 (Z^3)).card : ℝ) ≤ count9 I P := by
  subst Z
  rw [← mark_eq]
  exact (cube_product I P fun i hi => by rw [mark_eq]; exact_mod_cast hp i hi).2

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.square_product
#print axioms PhaseRecovery.Laurent.theorem_B3_product
