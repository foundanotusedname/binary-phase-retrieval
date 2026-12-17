import Pilot.PhaseRecovery.Valuation
import Pilot.PhaseRecovery.Modular
import Pilot.PhaseRecovery.NegativeMoment
import Pilot.PhaseRecovery.MixedSum

open Finset
noncomputable section
namespace PhaseRecovery.Laurent
open NegativeMoment (coeff)

def binary (X : Finset ℤ) : Poly := ∑ i ∈ X, mono i 1

theorem poly_sum_apply {ι : Type*} (S : Finset ι) (f : ι → Poly) (j : ℤ) :
    (∑ i ∈ S, f i) j = ∑ i ∈ S, f i j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => rw [sum_insert ha,sum_insert ha,Finsupp.add_apply,ih]

theorem binary_apply (X : Finset ℤ) (j : ℤ) : binary X j = if j ∈ X then 1 else 0 := by
  simp only [binary,poly_sum_apply,mono_apply,sum_ite_eq']

theorem binary_support (X : Finset ℤ) : (binary X).support = X := by
  ext i; simp [Finsupp.mem_support_iff,binary_apply]

theorem binary_mass (X : Finset ℤ) (p : ℤ) (hp : ¬ p ∣ 1) : mass (mark p) (binary X) = X.card := by
  rw [mass,binary_support]
  calc
    _ = ∑ _i ∈ X, (1:ℝ) := sum_congr rfl fun i hi => by simp [binary_apply,hi,mark,hp]
    _ = _ := by simp

theorem binary_square (X : Finset ℤ) (j : ℤ) : (binary X ^ 2) j = (R X X j : ℤ) := by
  rw [sq,← R_as_filter,card_filter,sum_product]
  simp only [binary,sum_mul,mul_sum,mono_mul,one_mul,poly_sum_apply,mono_apply,
    Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,add_comm,add_left_comm,add_assoc]

theorem binary_cube (X : Finset ℤ) (j : ℤ) : (binary X ^ 3) j = (coeff X j : ℤ) := by
  rw [pow_succ,sq,coeff,card_filter,triples,sum_product]
  simp only [sum_product,ts,binary,sum_mul,mul_sum,mono_mul,one_mul,poly_sum_apply,
    mono_apply,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,add_comm,add_left_comm,add_assoc]

theorem cube_support (X : Finset ℤ) : (binary X ^ 3).support = NegativeMoment.keys X := by
  ext j
  rw [Finsupp.mem_support_iff,binary_cube,NegativeMoment.mem_keys, Nat.cast_ne_zero,Nat.pos_iff_ne_zero]

theorem negSix_binary (X : Finset ℤ) : negSix (binary X) = NegativeMoment.S X := by
  simp only [negSix,mass,cube_support,binary_cube,Int.cast_natCast,Nat.abs_cast,NegativeMoment.S]

theorem omega_eq (v : ℕ) : omega v = v+(((v+2).choose 3 : ℝ)-v)/729 := by
  have h : ((v+2).choose 3 : ℝ) = tripleCount v := by
    induction v with
    | zero => norm_num [tripleCount]
    | succ v ih =>
      rw [show v.succ+2 = (v+2).succ from rfl,Nat.choose_succ_succ,Nat.cast_add,ih,
        Nat.cast_choose_two]
      unfold tripleCount
      push_cast
      ring
  rw [h,omega,charge]; ring

theorem theorem_B4 {ι : Type*} (X : Finset ℤ) (I : Finset ι) (P : ι → Poly)
    (hz : binary X = ∏ i ∈ I, P i) :
    (X.card : ℝ)^24 ≤ (tripleEnergy X : ℝ)^7 * negSix (binary X) ∧
    negSix (binary X) ≤ ∏ i ∈ I, omega (P i).support.card := by
  exact ⟨by rw [negSix_binary]; exact NegativeMoment.negative_sixth X, theorem_B4_product _ I P hz⟩

theorem odd_cube (X : Finset ℤ) : mass (mark 2) (binary X ^ 3) ≤ (X.card:ℝ)^2 := by
  rw [pow_succ]
  refine (mark_mass_mul 2 _ _).trans ((mul_le_mul_of_nonneg_right (square_two _)
    (mass_nonneg (mark_nonneg _) _)).trans ?_)
  rw [binary_mass _ _ (by norm_num),sq]

theorem mass18 (X : Finset ℤ) :
    18*((X.card:ℝ)^3 - 17*((X.card:ℝ)^2 + mass (mark 9) (binary X ^ 3))) ≤ tripleEnergy X := by
  have h : ∀ j : ℤ, 18*((coeff X j:ℝ)-17*(mark 2 (↑(coeff X j))+mark 9 (↑(coeff X j)))) ≤
      (coeff X j : ℝ)^2 := by
    intro j
    by_cases h18 : 18 ≤ coeff X j
    · have h' : (18:ℝ) ≤ coeff X j := by exact_mod_cast h18
      nlinarith only [mark_nonneg 2 (coeff X j),mark_nonneg 9 (coeff X j),h']
    have h' : (coeff X j:ℝ) ≤ 17 := by exact_mod_cast (show coeff X j ≤ 17 by omega)
    unfold mark
    split <;> split
    · rw [show coeff X j = 0 by omega]; norm_num
    all_goals nlinarith [sq_nonneg (coeff X j : ℝ)]
  have hs := sum_le_sum (s := NegativeMoment.keys X) (fun j _ => h j)
  have ho := odd_cube X
  rw [← NegativeMoment.sum_coeff_sq,Nat.cast_sum]
  simp only [mass,cube_support,binary_cube] at ho ⊢
  simp only [← mul_sum,sum_sub_distrib,sum_add_distrib,← Nat.cast_sum,NegativeMoment.sum_coeff,
    Nat.cast_pow] at hs
  simp only [Nat.cast_pow]
  linarith only [ho,hs]

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.theorem_B4
#print axioms PhaseRecovery.Laurent.mass18
