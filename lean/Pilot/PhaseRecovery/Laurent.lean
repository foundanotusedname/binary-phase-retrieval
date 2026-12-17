import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

open Finset
noncomputable section
namespace PhaseRecovery.Laurent

abbrev Poly := AddMonoidAlgebra ℤ ℤ

def mono (i x : ℤ) : Poly := AddMonoidAlgebra.single i x

def mass (w : ℤ → ℝ) (P : Poly) : ℝ := ∑ i ∈ P.support, w (P i)

def mark (m x : ℤ) : ℝ := if m ∣ x then 0 else 1

def keys (m : ℤ) (P : Poly) := P.support.filter fun i => ¬ m ∣ P i

theorem mark_eq (m : ℤ) (P : Poly) : mass (mark m) P = (keys m P).card := by
  rw [mass,keys,card_filter,Nat.cast_sum]
  exact sum_congr rfl fun i _ => by by_cases h : m ∣ P i <;> simp [mark,h]

theorem keys_mem (m i : ℤ) (P : Poly) : i ∈ keys m P ↔ ¬ m ∣ P i := by
  rw [keys,mem_filter,Finsupp.mem_support_iff]
  exact and_iff_right_of_imp (fun h he => h (by rw [he]; exact dvd_zero _))

theorem mass_nonneg {w : ℤ → ℝ} (hw : ∀ x, 0 ≤ w x) (P : Poly) : 0 ≤ mass w P :=
  sum_nonneg fun _ _ => hw _

theorem mass_on {w : ℤ → ℝ} (hz : w 0 = 0) {P : Poly} {S : Finset ℤ} (hs : P.support ⊆ S) :
    mass w P = ∑ i ∈ S, w (P i) := by
  refine sum_subset hs fun i _ hi => ?_
  rw [show P i = 0 from Classical.byContradiction (fun h => hi (Finsupp.mem_support_iff.mpr h)),hz]

theorem mass_zero (w : ℤ → ℝ) : mass w 0 = 0 := by simp [mass]

theorem mono_apply (i x j : ℤ) : mono i x j = if i = j then x else 0 := by
  exact AddMonoidAlgebra.single_apply

theorem mass_mono {w : ℤ → ℝ} (hz : w 0 = 0) (i x : ℤ) : mass w (mono i x) = w x := by
  have h : (mono i x).support ⊆ {i} := by
    intro j hj
    by_contra h
    exact Finsupp.mem_support_iff.mp hj (by rw [mono_apply,if_neg (by simpa [eq_comm] using h)])
  rw [mass_on hz h,sum_singleton,mono_apply,if_pos rfl]

theorem mass_one {w : ℤ → ℝ} (hz : w 0 = 0) : mass w 1 = w 1 := mass_mono hz 0 1

theorem mass_add {w : ℤ → ℝ} (hz : w 0 = 0) (ha : ∀ x y, w (x+y) ≤ w x+w y) (P Q : Poly) :
    mass w (P+Q) ≤ mass w P + mass w Q := by
  have h : (P+Q).support ⊆ P.support ∪ Q.support := Finsupp.support_add
  rw [mass_on hz h,mass_on hz (subset_union_left (s₂ := Q.support) (s₁ := P.support)),
    mass_on hz (subset_union_right (s₁ := P.support) (s₂ := Q.support)),← sum_add_distrib]
  exact sum_le_sum fun _ _ => ha _ _

theorem weight_sum {w : ℤ → ℝ} (hz : w 0 = 0) (ha : ∀ x y, w (x+y) ≤ w x+w y)
    {ι : Type*} (S : Finset ι) (f : ι → ℤ) : w (∑ i ∈ S, f i) ≤ ∑ i ∈ S, w (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hz]
  | @insert a S h ih =>
    rw [sum_insert h,sum_insert h]
    exact (ha _ _).trans (add_le_add le_rfl ih)

theorem mass_conv {w : ℤ → ℝ} (hz : w 0 = 0) (hw : ∀ x, 0 ≤ w x)
    (ha : ∀ x y, w (x+y) ≤ w x+w y) (P Q : Poly) :
    mass w (P*Q) ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support, w (P i*Q j) := by
  let S := (P*Q).support
  calc
    _ ≤ ∑ k ∈ S, ∑ i ∈ P.support, ∑ j ∈ Q.support, w (if i+j=k then P i*Q j else 0) := by
      refine sum_le_sum fun k _ => ?_
      rw [AddMonoidAlgebra.mul_apply]
      unfold Finsupp.sum
      exact (weight_sum hz ha _ _).trans (sum_le_sum fun i _ => weight_sum hz ha _ _)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      simp only [apply_ite w,hz,sum_ite_eq]
      split <;> [exact le_rfl; exact hw _]

theorem mass_mul {w : ℤ → ℝ} (hz : w 0 = 0) (hw : ∀ x, 0 ≤ w x)
    (ha : ∀ x y, w (x+y) ≤ w x+w y) (hm : ∀ x y, w (x*y) ≤ w x*w y) (P Q : Poly) :
    mass w (P*Q) ≤ mass w P * mass w Q := by
  refine (mass_conv hz hw ha P Q).trans ?_
  rw [mass,mass,sum_mul]
  exact sum_le_sum fun i _ => by rw [mul_sum]; exact sum_le_sum fun j _ => hm _ _

theorem mono_sum (P : Poly) : ∑ i ∈ P.support, mono i (P i) = P := by
  exact Finsupp.sum_single P

theorem mono_mul (i j x y : ℤ) : mono i x * mono j y = mono (i+j) (x*y) :=
  AddMonoidAlgebra.single_mul_single

theorem mono_pow (i x : ℤ) (n : ℕ) : mono i x ^ n = mono (n • i) (x^n) :=
  AddMonoidAlgebra.single_pow n

theorem mono_nat (i x : ℤ) (n : ℕ) : (n:Poly)*mono i x = mono i (↑n*x) := by
  induction n with
  | zero => simp [mono]
  | succ n ih =>
    rw [Nat.cast_succ,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,ih]
    exact (Finsupp.single_add _ _ _).symm

theorem nat_apply (P : Poly) (n : ℕ) (i : ℤ) : ((n:Poly)*P) i = ↑n*P i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,Finsupp.add_apply,ih]

theorem mass_nat {w : ℤ → ℝ} {c : ℝ} (hz : w 0 = 0) (n : ℕ)
    (h : ∀ x, w (↑n*x) ≤ c*w x) (P : Poly) : mass w ((n:Poly)*P) ≤ c*mass w P := by
  have hs : ((n:Poly)*P).support ⊆ P.support := by
    intro i hi
    rw [Finsupp.mem_support_iff] at hi ⊢
    rw [nat_apply] at hi
    exact right_ne_zero_of_mul hi
  rw [mass_on hz hs,mass,mul_sum]
  exact sum_le_sum fun i _ => by rw [nat_apply]; exact h _

theorem mark_zero (n : ℤ) : mark n 0 = 0 := if_pos (dvd_zero n)

theorem mark_nonneg (n x : ℤ) : 0 ≤ mark n x := by unfold mark; split <;> norm_num

theorem mark_le (n x : ℤ) : mark n x ≤ 1 := by unfold mark; split <;> norm_num

theorem mark_add (n x y : ℤ) : mark n (x+y) ≤ mark n x + mark n y := by
  by_cases h : n ∣ x
  · by_cases g : n ∣ y
    · simp [mark,h,g,dvd_add h g]
    · simpa only [mark,if_pos h,if_neg g,zero_add] using mark_le n (x+y)
  · exact (mark_le _ _).trans (le_add_of_le_of_nonneg (by simp [mark,h]) (mark_nonneg _ _))

theorem mark_mul (n x y : ℤ) : mark n (x*y) ≤ mark n x * mark n y := by
  by_cases h : n ∣ x
  · simp [mark,h,dvd_mul_of_dvd_left h y]
  by_cases g : n ∣ y
  · simp [mark,g,dvd_mul_of_dvd_right g x]
  simpa only [mark,if_neg h,if_neg g,one_mul] using mark_le n (x*y)

theorem mark_mono {p q : ℤ} (hp : p ∣ q) (x : ℤ) : mark p x ≤ mark q x := by
  by_cases h : q ∣ x
  · simp [mark,h,hp.trans h]
  · exact (mark_le _ _).trans_eq (if_neg h).symm

theorem mark_mass_add (p : ℤ) (P Q : Poly) :
    mass (mark p) (P+Q) ≤ mass (mark p) P + mass (mark p) Q :=
  mass_add (mark_zero _) (mark_add _) _ _

theorem mark_mass_mul (p : ℤ) (P Q : Poly) :
    mass (mark p) (P*Q) ≤ mass (mark p) P * mass (mark p) Q :=
  mass_mul (mark_zero _) (mark_nonneg _) (mark_add _) (mark_mul _) _ _

theorem mark_cross (p x y : ℤ) : mark (p^2) (x*y) ≤
    mark (p^2) x*mark p y + mark p x*(mark (p^2) y - mark p y) := by
  have h3 := mark_mul (p^2) x y
  by_cases hx : p ∣ x <;> by_cases hy : p ∣ y
  · have hxy : p^2 ∣ x*y := by rw [sq]; exact mul_dvd_mul hx hy
    simp [mark,hx,hy,hxy]
  · have hy' : ¬ p^2 ∣ y := fun h => hy ((dvd_pow_self p (by decide : 2 ≠ 0)).trans h)
    simpa only [mark,if_pos hx,if_neg hy,if_neg hy',mul_one,zero_mul,add_zero] using h3
  · have hx' : ¬ p^2 ∣ x := fun h => hx ((dvd_pow_self p (by decide : 2 ≠ 0)).trans h)
    simpa only [mark,if_pos hy,if_neg hx,if_neg hx',mul_zero,one_mul,sub_zero,zero_add] using h3
  · have hx' : ¬ p^2 ∣ x := fun h => hx ((dvd_pow_self p (by decide : 2 ≠ 0)).trans h)
    have hy' : ¬ p^2 ∣ y := fun h => hy ((dvd_pow_self p (by decide : 2 ≠ 0)).trans h)
    simpa only [mark,if_neg hx,if_neg hy,if_neg hx',if_neg hy',sub_self,mul_zero,add_zero] using h3

theorem mass_cross (p : ℤ) (P Q : Poly) : mass (mark (p^2)) (P*Q) ≤
    mass (mark (p^2)) P * mass (mark p) Q + mass (mark p) P * (mass (mark (p^2)) Q - mass (mark p) Q) := by
  refine (mass_conv (mark_zero _) (mark_nonneg _) (mark_add _) P Q).trans ?_
  unfold mass
  rw [sum_mul,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ _ => mark_cross _ _ _

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.mass_conv
#print axioms PhaseRecovery.Laurent.mass_mul
#print axioms PhaseRecovery.Laurent.mass_cross
