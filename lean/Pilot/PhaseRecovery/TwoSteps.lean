import Pilot.PhaseRecovery.IntegerFilter
import Mathlib.Data.Real.Sqrt

open Finset
noncomputable section
namespace PhaseRecovery.Laurent
open NegativeMoment (coeff)

def thin (X : Finset ℤ) : Poly := (binary X ^ 3).filter (fun j => coeff X j = 6)
def rem6 (X : Finset ℤ) := binary X ^ 3 - thin X

theorem thin_apply (X : Finset ℤ) (i : ℤ) : thin X i = if coeff X i = 6 then 6 else 0 := by
  rw [thin,Finsupp.filter_apply,binary_cube]; split <;> simp_all

theorem few_repeats (X : Finset ℤ) (i : ℤ) (hi : i ∈ NegativeMoment.keys X) (h : coeff X i < 6) :
    i ∈ (X ×ˢ X).image (fun p => p.1+p.1+p.2) := by
  obtain ⟨⟨a,b,c⟩,hp,rfl⟩ := mem_image.mp hi
  simp only [triples,mem_product] at hp
  obtain ⟨ha,hb,hc⟩ := hp
  by_cases e : a=b
  · subst b; exact mem_image.mpr ⟨(a,c),mem_product.mpr ⟨ha,hc⟩,rfl⟩
  by_cases f : a=c
  · subst c; exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,by dsimp [ts]; ring⟩
  by_cases g : b=c
  · subst c; exact mem_image.mpr ⟨(b,a),mem_product.mpr ⟨hb,ha⟩,by dsimp [ts]; ring⟩
  have hs : orbit3 (a,b,c) ⊆ (triples X).filter (fun p => ts p = ts (a,b,c)) := by
    intro p hp
    simp only [orbit3,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [ts,triples,ha,hb,hc,add_comm,add_left_comm,add_assoc]
  have he : (orbit3 (a,b,c)).card = 6 := by
    simp [orbit3,card_insert_eq_ite,e,f,g,Ne.symm e,Ne.symm f,Ne.symm g]
  have hcard := card_le_card hs
  rw [he] at hcard
  exact False.elim ((not_le_of_gt h) hcard)

theorem rem6_en (X : Finset ℤ) : en (rem6 X) ≤ 25*(X.card:ℝ)^2+7*M X := by
  let S := NegativeMoment.keys X
  let U := S.filter fun j => coeff X j < 6
  have hs : (rem6 X).support ⊆ S := by
    intro i hi
    rw [Finsupp.mem_support_iff,rem6,Finsupp.sub_apply,binary_cube,thin_apply] at hi
    rw [show S = NegativeMoment.keys X from rfl,NegativeMoment.mem_keys]; split at hi <;> omega
  have hu : U.card ≤ X.card^2 := by
    have h : U ⊆ (X ×ˢ X).image (fun p => p.1+p.1+p.2) := fun i hi =>
      few_repeats X i (mem_filter.mp hi).1 (mem_filter.mp hi).2
    simpa only [card_product,sq] using (card_le_card h).trans card_image_le
  have hsmall : (∑ j ∈ S, if coeff X j < 6 then (25:ℝ) else 0) ≤ 25*(X.card:ℝ)^2 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (by norm_num)
  refine le_trans ?_ (add_le_add hsmall (large_coeff_sq X))
  rw [en,mass_on (by simp) hs,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [rem6,Finsupp.sub_apply,binary_cube,thin_apply]
  rcases lt_trichotomy (coeff X j) 6 with h|h|h
  · simp only [if_pos h,if_neg h.ne,if_neg (not_lt.mpr h.le),sub_zero,Int.cast_natCast,add_zero]
    have h5 : (coeff X j:ℝ) ≤ 5 := by exact_mod_cast (show coeff X j ≤ 5 by omega)
    nlinarith [Nat.cast_nonneg (α := ℝ) (coeff X j)]
  · simp [h]
  · simp [h,not_lt.mpr h.le,Ne.symm h.ne]

def diff (a : ℤ) : Poly := 1 - mono a 1
def two (a b : ℤ) := diff a * diff b

theorem diff_apply (a : ℤ) (P : Poly) (i : ℤ) : (diff a*P) i = P i - P (i-a) := by
  rw [diff,sub_mul,one_mul,Finsupp.sub_apply,mono,AddMonoidAlgebra.single_mul_apply,one_mul,
    sub_eq_neg_add]
  ring_nf

theorem two_apply (a b : ℤ) (P : Poly) (i : ℤ) :
    (two a b * P) i = P i - P (i-b) - (P (i-a) - P (i-a-b)) := by
  rw [two,mul_assoc,diff_apply,diff_apply,diff_apply]

theorem diff_wt (a : ℤ) : wt (diff a) ≤ 2 := by
  let w := fun x : ℤ => |(x:ℝ)|
  have hz : w 0 = 0 := by simp [w]
  have he : diff a = 1 + mono a (-1) := by
    ext j; rw [diff,Finsupp.sub_apply,Finsupp.add_apply,mono_apply,mono_apply]; split <;> ring
  rw [he]
  refine (mass_add hz (fun x y => by simp only [w,Int.cast_add]; exact abs_add_le _ _) _ _).trans ?_
  rw [mass_one hz,mass_mono hz]; norm_num [w]

theorem two_wt (a b : ℤ) : wt (two a b) ≤ 4 := by
  refine (wt_mul _ _).trans ((mul_le_mul (diff_wt a) (diff_wt b) (wt_nonneg _) (by norm_num)).trans ?_)
  norm_num

theorem two_en (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) : 4 ≤ en (two a b) := by
  have he (i : ℤ) : two a b i = (if i=0 then 1 else 0) - (if i=b then 1 else 0) -
      ((if i=a then 1 else 0) - (if i=a+b then 1 else 0)) := by
    have h := two_apply a b 1 i
    rw [mul_one] at h
    have one (j : ℤ) : (1:Poly) j = if j=0 then 1 else 0 := by
      change mono 0 1 j = _; simp [mono_apply,eq_comm]
    simp only [one,sub_eq_zero,sub_eq_iff_eq_add,zero_add,add_comm b a] at h
    exact h
  rw [en_eq,corr,two_apply,rev_apply,rev_apply,rev_apply,rev_apply]
  simp only [neg_zero,zero_sub,neg_neg,neg_sub,sub_neg_eq_add,he]
  simp [ha,hb,Ne.symm ha,Ne.symm hb]
  split_ifs <;> norm_num <;> omega

theorem diff_cube (a : ℤ) : diff a ^ 3 = diff (3*a) + 3*((mono a 1)^2-mono a 1) := by
  have h : mono a 1 ^ 3 = mono (3*a) 1 := by rw [mono_pow]; simp
  unfold diff
  rw [show (1-mono a 1)^3 = 1 - mono a 1 ^ 3 + 3*((mono a 1)^2-mono a 1) by ring,h]

theorem two_cube (a b : ℤ) : ∃ D : Poly, two a b ^ 3 = two (3*a) (3*b) + 3*D := by
  unfold two
  rw [mul_pow,diff_cube,diff_cube]
  let A := (mono a 1)^2-mono a 1
  let B := (mono b 1)^2-mono b 1
  exact ⟨A*diff (3*b)+diff (3*a)*B+3*A*B,by unfold A B; ring⟩

theorem mark_support (p : ℤ) (P : Poly) : mass (mark p) P ≤ wt P := by
  unfold wt mass
  refine sum_le_sum fun i hi => (mark_le _ _).trans ?_
  have h := Finsupp.mem_support_iff.mp hi
  dsimp only
  rw [← Int.cast_abs]
  exact_mod_cast (show 1 ≤ |P i| from by have := abs_pos.mpr h; omega)

theorem mark_en (p : ℤ) (P : Poly) : mass (mark p) (-P) ≤ en P := by
  rw [mass,Finsupp.support_neg,en,mass]
  refine sum_le_sum fun i hi => (mark_le _ _).trans ?_
  have h := Finsupp.mem_support_iff.mp hi
  have e : 1 ≤ |(P i:ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast (show 1 ≤ |P i| from by have := abs_pos.mpr h; omega)
  nlinarith only [e,sq_abs (P i:ℝ)]

theorem diff_mod (a : ℤ) : mass (mark 9) (diff a ^ 3) ≤ 4 := by
  have h := (mark_support 3 (diff a)).trans (diff_wt a)
  have hn := mass_nonneg (mark_nonneg 3) (diff a)
  refine (cube_nine _).trans ?_
  unfold tripleCount
  calc
    _ ≤ (2:ℝ)*(2+1)*(2+2)/6 := by gcongr
    _ = 4 := by norm_num

theorem two_mod (a b : ℤ) (X : Finset ℤ) :
    mass (mark 9) (two (3*a) (3*b)*thin X) ≤
      mass (mark 9) ((two a b*binary X)^3) + 16*en (rem6 X) := by
  obtain ⟨D,hD⟩ := two_cube a b
  have ht : mass (mark 3) (thin X) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [thin_apply]; split <;> norm_num [mark]
  have hz : mass (mark 9) (3*((-D)*thin X)) ≤ 0 := by
    have h := mass_link (mark_zero 9) 3 (v := mark 3) (c := 1) (fun x => by
      norm_num only [Nat.cast_ofNat,one_mul]
      exact mark_lift (p := 3) (q := 9) (f := fun y => 3*y) (fun y hy => show (3:ℤ)*3 ∣ 3*y from mul_dvd_mul (dvd_refl 3) hy) x) ((-D)*thin X)
    norm_num only [Nat.cast_ofNat,one_mul] at h
    exact h.trans ((mark_mass_mul 3 _ _).trans (by rw [ht,mul_zero]))
  have he : two (3*a) (3*b)*thin X = ((two a b*binary X)^3 + two a b^3*(-rem6 X)) + 3*((-D)*thin X) := by
    rw [mul_pow,hD,rem6]; ring
  rw [he]
  refine (mark_mass_add _ _ _).trans ((add_le_add ((mark_mass_add _ _ _).trans (add_le_add le_rfl ?_)) hz).trans (by rw [add_zero]))
  refine (mark_mass_mul 9 _ _).trans (mul_le_mul ?_ (mark_en _ _) (mass_nonneg (mark_nonneg _) _) (by norm_num))
  rw [two,mul_pow]
  exact (mark_mass_mul _ _ _).trans ((mul_le_mul (diff_mod a) (diff_mod b) (mass_nonneg (mark_nonneg _) _)
    (by norm_num)).trans (by norm_num))

theorem two_thin (a b : ℤ) (X : Finset ℤ) :
    en (two a b*thin X) ≤ 144*mass (mark 9) (two a b*thin X) := by
  rw [en,mass,mass,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h (x y z w : ℤ) (hx : x=6 ∨ x=0) (hy : y=6 ∨ y=0) (hz : z=6 ∨ z=0) (hw : w=6 ∨ w=0) :
      ((↑(x-y-(z-w)):ℝ)^2) ≤ 144*mark 9 (x-y-(z-w)) := by
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;>
      rcases hw with rfl|rfl <;> norm_num [mark]
  rw [two_apply]
  apply h <;> rw [thin_apply] <;> split <;> simp

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.rem6_en
#print axioms PhaseRecovery.Laurent.two_en
#print axioms PhaseRecovery.Laurent.two_mod
#print axioms PhaseRecovery.Laurent.two_thin
