import Pilot.PhaseRecovery.PowerWeight
import Mathlib.Data.Nat.Choose.Cast

open Finset
noncomputable section
namespace PhaseRecovery.Laurent

def cost3 (x : ℤ) : ℝ := if x = 0 then 0 else 1 / (729:ℝ)^(padicValInt 3 x)

def omega (v : ℕ) : ℝ := charge (1/729) v

def negSix (P : Poly) := mass (fun x => (|(x:ℝ)|⁻¹)^6) (P^3)

theorem cost3_zero : cost3 0 = 0 := if_pos rfl

theorem cost3_one : cost3 1 = 1 := by
  have h : padicValInt 3 1 = 0 := padicValInt.eq_zero_of_not_dvd (by norm_num)
  simp [cost3,h]

theorem cost3_nonneg (x : ℤ) : 0 ≤ cost3 x := by unfold cost3; split <;> positivity

theorem cost3_le (x : ℤ) : cost3 x ≤ 1 := by
  unfold cost3; split
  · norm_num
  · exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)

theorem cost3_mul (x y : ℤ) : cost3 (x*y) = cost3 x * cost3 y := by
  by_cases hx : x=0
  · simp [hx,cost3_zero]
  by_cases hy : y=0
  · simp [hy,cost3_zero]
  rw [cost3,if_neg (mul_ne_zero hx hy),padicValInt.mul hx hy,pow_add,cost3,if_neg hx,cost3,if_neg hy]
  ring

theorem cost3_step (x : ℤ) : cost3 (3*x) ≤ 1/729*cost3 x := by
  have h : padicValInt 3 3 = 1 := padicValInt_self (p := 3)
  rw [cost3_mul,show cost3 3 = 1/729 by simp [cost3,h]]

theorem cost3_add (x y : ℤ) : cost3 (x+y) ≤ cost3 x + cost3 y := by
  by_cases hx : x=0
  · simp [hx,cost3_zero]
  by_cases hy : y=0
  · simp [hy,cost3_zero]
  by_cases hxy : x+y=0
  · rw [hxy,cost3_zero]; exact add_nonneg (cost3_nonneg _) (cost3_nonneg _)
  let m := min (padicValInt 3 x) (padicValInt 3 y)
  have hd : ((3:ℕ):ℤ)^m ∣ x+y := dvd_add
    ((padicValInt_dvd_iff (p := 3) m x).mpr (Or.inr (min_le_left _ _)))
    ((padicValInt_dvd_iff (p := 3) m y).mpr (Or.inr (min_le_right _ _)))
  have hm : m ≤ padicValInt 3 (x+y) := ((padicValInt_dvd_iff _ _).mp hd).resolve_left hxy
  have h : cost3 (x+y) ≤ 1/(729:ℝ)^m := by
    rw [cost3,if_neg hxy]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  refine h.trans ?_
  rcases le_total (padicValInt 3 x) (padicValInt 3 y) with h1|h1
  · rw [show m = padicValInt 3 x from min_eq_left h1,← show cost3 x = _ from if_neg hx]
    exact le_add_of_nonneg_right (cost3_nonneg _)
  · rw [show m = padicValInt 3 y from min_eq_right h1,← show cost3 y = _ from if_neg hy]
    exact le_add_of_nonneg_left (cost3_nonneg _)

theorem inv_le_cost3 (x : ℤ) : (|(x:ℝ)|⁻¹)^6 ≤ cost3 x := by
  by_cases hx : x=0
  · simp [hx,cost3_zero]
  have h := Int.natAbs_le_of_dvd_ne_zero (padicValInt_dvd (p := 3) x) hx
  have h' : (3:ℝ)^padicValInt 3 x ≤ |(x:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    rw [Int.natAbs_pow,Int.natAbs_natCast] at h
    exact_mod_cast h
  rw [cost3,if_neg hx,inv_pow,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h' 6)
  rw [← pow_mul,mul_comm, pow_mul,show (3:ℝ)^6 = 729 by norm_num]

theorem cost3_cube (P : Poly) : mass cost3 (P^3) ≤ omega P.support.card := by
  have h := cube_weight (b := fun _ => 1) cost3_zero cost3_add (by norm_num : (0:ℝ) ≤ 1/729)
    cost3_zero cost3_nonneg cost3_add (fun x y => (cost3_mul x y).le) cost3_le (cost3_le _)
    cost3_step (fun _ => cost3_le _) (fun _ => Or.inr rfl) P P.support
  rw [mono_sum,sum_const,nsmul_eq_mul,mul_one] at h
  exact h

theorem omega_nonneg (v : ℕ) : 0 ≤ omega v := by
  have h : 0 ≤ tripleCount (v:ℝ) := by unfold tripleCount; positivity
  unfold omega charge
  linarith only [h,Nat.cast_nonneg (α := ℝ) v]

theorem cost3_product {ι : Type*} (I : Finset ι) (P : ι → Poly) :
    mass cost3 ((∏ i ∈ I, P i)^3) ≤ ∏ i ∈ I, omega (P i).support.card := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty,one_pow,mass_one cost3_zero,cost3_one]
  | @insert i I hi ih =>
    rw [prod_insert hi,prod_insert hi,mul_pow]
    refine (mass_mul cost3_zero cost3_nonneg cost3_add (fun x y => (cost3_mul x y).le) _ _).trans ?_
    exact mul_le_mul (cost3_cube _) ih (mass_nonneg cost3_nonneg _) (omega_nonneg _)

theorem theorem_B4_product {ι : Type*} (Z : Poly) (I : Finset ι) (P : ι → Poly)
    (h : Z = ∏ i ∈ I, P i) : negSix Z ≤ ∏ i ∈ I, omega (P i).support.card := by
  subst Z
  refine le_trans ?_ (cost3_product I P)
  exact sum_le_sum fun _ _ => inv_le_cost3 _

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.cost3_add
#print axioms PhaseRecovery.Laurent.inv_le_cost3
#print axioms PhaseRecovery.Laurent.theorem_B4_product
