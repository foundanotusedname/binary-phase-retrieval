import Pilot.PhaseRecovery.SparseLimit
import Pilot.PhaseRecovery.FilterLimit
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Group.UniqueProds.Basic

open Finset Filter Asymptotics
noncomputable section
namespace PhaseRecovery.Laurent

theorem absorb_reciprocal (D P : Poly) (hd : D ≠ 0) (hr : ¬ Nonreciprocal D)
    (hp : Nonreciprocal P) : Nonreciprocal (D*P) := by
  unfold Nonreciprocal at hr hp ⊢
  obtain ⟨i,hi⟩ := not_not.mp hr
  rintro ⟨j,hj⟩
  apply hp
  refine ⟨-i+j,?_⟩
  have h0 : mono (-i) 1 * mono i 1 = 1 := by rw [mono_mul,neg_add_cancel,one_mul]; rfl
  have he : mono (-i) 1 * mono j 1 = mono (-i+j) 1 := by rw [mono_mul,one_mul]
  rw [rev_mul] at hj
  have h1 : mono (-i) 1 * (mono i 1 * D * rev P) = D * rev P := by
    rw [← mul_assoc,← mul_assoc,h0,one_mul]
  have h2 : mono (-i) 1 * (mono j 1 * (D * P)) = D * (mono (-i+j) 1 * P) := by rw [← he]; ring
  rcases hi with hi|hi <;> rcases hj with hj|hj <;> rw [hi] at hj <;>
    have h := congrArg (fun A : Poly => mono (-i) 1 * A) hj <;>
    simp only [neg_mul,mul_neg,h1,h2,neg_inj] at h
  · exact Or.inl (mul_left_cancel₀ hd h)
  · exact Or.inr (mul_left_cancel₀ hd (by rw [mul_neg]; exact h))
  · exact Or.inr (mul_left_cancel₀ hd (by rw [mul_neg]; exact neg_eq_iff_eq_neg.mp h))
  · exact Or.inl (mul_left_cancel₀ hd h)

variable {ι : Type*}

def extra (I : Finset ι) : Finset (Option ι) := insertNone I

def prepend (D : Poly) (P : ι → Poly) : Option ι → Poly
  | none => D
  | some i => P i

theorem extra_prod {R : Type*} [CommMonoid R] (I : Finset ι) (D : Poly) (P : ι → Poly) (w : Poly → R) :
    (∏ i ∈ extra I, w (prepend D P i)) = w D * ∏ i ∈ I, w (P i) := by
  classical
  rw [extra,prod_insertNone]
  rfl

theorem remainder_count (θ : ℝ) (hθ : 1 < θ)
    (smyth : ∀ P : Poly, Nonreciprocal P → θ ≤ mahler P)
    (X : Finset ℤ) (hx : X.Nonempty) (D : Poly) (I : Finset ι) (P : ι → Poly)
    (hz : binary X = D * ∏ i ∈ I, P i) (hp : ∀ i ∈ I, Nonreciprocal (P i)) :
    (I.card:ℝ) ≤ Real.log X.card / (2*Real.log θ) := by
  classical
  by_cases hr : Nonreciprocal D
  · have he : binary X = ∏ i ∈ extra I, prepend D P i := hz.trans (extra_prod I D P id).symm
    have h := smyth_count θ hθ smyth X hx (extra I) (prepend D P) he (by
      rintro (_|i) hi
      · exact hr
      · exact hp i (by simpa [extra] using hi))
    rw [extra,card_insertNone,Nat.cast_add,Nat.cast_one] at h
    linarith only [h]
  have hd : D ≠ 0 := by
    intro h
    obtain ⟨x,hx⟩ := hx
    rw [h,zero_mul] at hz
    have h1 := binary_apply X x
    rw [hz,if_pos hx] at h1
    exact zero_ne_one h1
  rcases I.eq_empty_or_nonempty with he|⟨j,hj⟩
  · rw [he,card_empty,Nat.cast_zero]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast card_pos.mpr hx)) (by have := Real.log_pos hθ; positivity)
  let Q := fun i => if i = j then D*P j else P i
  have he : binary X = ∏ i ∈ I, Q i := by
    rw [hz,← mul_prod_erase I P hj,← mul_prod_erase I Q hj,← mul_assoc]
    have he' : (∏ i ∈ I.erase j, Q i) = ∏ i ∈ I.erase j, P i :=
      prod_congr rfl fun i hi => if_neg (mem_erase.mp hi).1
    rw [he',show Q j = D*P j from if_pos rfl]
  refine smyth_count θ hθ smyth X hx I Q he ?_
  intro i hi
  unfold Q
  split
  · exact absorb_reciprocal D _ hd hr (hp j hj)
  · exact hp i hi

theorem omega_cube (v : ℕ) : omega v ≤ (v:ℝ)^3 := by
  unfold omega charge tripleCount
  cases v with
  | zero => norm_num
  | succ v =>
    push_cast
    have hv : (0:ℝ) ≤ v := Nat.cast_nonneg _
    linarith only [hv,sq_nonneg (v:ℝ),pow_nonneg hv 3]

theorem remainder_mass (θ : ℝ) (hθ : 1 < θ)
    (smyth : ∀ P : Poly, Nonreciprocal P → θ ≤ mahler P)
    (X : Finset ℤ) (hx : X.Nonempty) (D H : Poly) (I : Finset ι) (P : ι → Poly)
    (hz : binary X = D * ∏ i ∈ I, P i) (hp : ∀ i ∈ I, Nonreciprocal (P i))
    (hs : ∀ i ∈ I, (P i).support.card ≤ 5) :
    (∏ i ∈ extra I, omega (prepend (H*D) P i).support.card) ≤
      ((H*D).support.card:ℝ)^3 * (X.card:ℝ)^(bZero θ) := by
  rw [extra_prod I (H*D) P (fun A => omega A.support.card)]
  refine mul_le_mul (omega_cube _) ?_ (prod_nonneg fun i _ => omega_nonneg _) (by positivity)
  have hi := remainder_count θ hθ smyth X hx D I P hz hp
  refine le_trans ?_ (sparse_pow θ hθ (5*735/729) (by norm_num) _ _ (card_pos.mpr hx) hi)
  rw [← prod_const (s := I)]
  exact prod_le_prod (fun i _ => omega_nonneg _) fun i h => omega_five _ (hs i h)

theorem root_scale (n h v b δ : ℝ) (hn : 0 < n) (hh : 0 < h) (hv : 0 ≤ v)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hm : (1-δ)*n^3/(12^8*h^21) ≤ v^3*n^b) :
    (1-δ)*(12:ℝ)^((-8:ℝ)/3)*n^((3-b)/3)/h^7 ≤ v := by
  have he : ((12:ℝ)^((-8:ℝ)/3))^3 = (12^8:ℝ)⁻¹ := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 12),
      show (-8:ℝ)/3*↑(3:ℕ) = -↑(8:ℕ) by norm_num,Real.rpow_neg (by norm_num),Real.rpow_natCast]
  have hf : (n^((3-b)/3))^3 = n^3/n^b := by
    rw [← Real.rpow_mul_natCast hn.le,show (3-b)/3*↑(3:ℕ) = ↑(3:ℕ)-b by push_cast; ring,
      Real.rpow_sub hn,Real.rpow_natCast]
  by_contra! hlt
  have hpow := pow_lt_pow_left₀ hlt hv (by decide : 3 ≠ 0)
  rw [div_pow,mul_pow,mul_pow,he,hf,← pow_mul] at hpow
  have h1 : (1-δ)^3 ≤ 1-δ := by nlinarith only [mul_nonneg (sq_nonneg (1-δ)) hd.le,hd,hd1,sq_nonneg δ, mul_nonneg hd.le (sub_nonneg.mpr hd1)]
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ n^3 by positivity)
  rw [div_le_iff₀ (by positivity)] at hm
  have hnb := Real.rpow_pos_of_pos hn b
  have heq : (1-δ)^3*(12^8:ℝ)⁻¹*(n^3/n^b)/h^(7*3) = (1-δ)^3*n^3/(12^8*n^b*h^21) := by
    rw [show 7*3 = (21:ℕ) from rfl]; ring
  rw [heq,lt_div_iff₀ (by positivity)] at hpow
  linarith only [hm,h2,hpow]

theorem eventual_remainder {α : Type*} {l : Filter α} (θ : ℝ) (hθ : 1 < θ)
    (smyth : ∀ P : Poly, Nonreciprocal P → θ ≤ mahler P)
    (X : α → Finset ℤ) (H : α → Poly) (hn : Tendsto (fun i => (X i).card) l atTop)
    (hh : ∀ i, H i ≠ 0) (hu : (fun i => wt (H i)) =o[l] (fun i => ((X i).card:ℝ)))
    (hm : (fun i => wt (H i)^3*M (X i)) =o[l] (fun i => ((X i).card:ℝ)^3))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ (D : Poly) (ι : Type) (I : Finset ι) (P : ι → Poly), binary (X i) = D*∏ j ∈ I, P j →
      (∀ j ∈ I, Nonreciprocal (P j)) → (∀ j ∈ I, (P j).support.card ≤ 5) →
      (1-ε)*(12:ℝ)^((-8:ℝ)/3)*((X i).card:ℝ)^((3-bZero θ)/3)/wt (H i)^7 ≤ ((H i*D).support.card:ℝ) := by
  let δ := min ε 1
  have hd : 0 < δ := lt_min hε one_pos
  filter_upwards [eventual_B6 X H hn hh hu hm δ hd,hn.eventually (eventually_ge_atTop 1)] with i hi hi'
  intro D ι I P hz hp hs
  have hn' : (0:ℝ) < (X i).card := Nat.cast_pos.mpr hi'
  have hh' : 0 < wt (H i) := lt_of_lt_of_le zero_lt_one (wt_integral _ (hh i)).1
  have he : H i*binary (X i) = ∏ j ∈ extra I, prepend (H i*D) P j := by
    rw [hz,← mul_assoc]; exact (extra_prod I (H i*D) P id).symm
  have h := (hi _ _ _ he).trans (remainder_mass θ hθ smyth _ (card_pos.mp hi') D (H i) I P hz hp hs)
  refine le_trans ?_ (root_scale _ _ _ _ δ hn' hh' (by positivity) hd (min_le_right _ _) h)
  have hδε : δ ≤ ε := min_le_left _ _
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (sub_le_sub_left hδε _) (by positivity)) (by positivity)) (by positivity)

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.remainder_count
#print axioms PhaseRecovery.Laurent.eventual_remainder
