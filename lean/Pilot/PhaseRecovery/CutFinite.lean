import Pilot.PhaseRecovery.CutPeak

open Finset Matrix
noncomputable section
namespace PhaseRecovery.Cut
open Expansion
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def loss (X Z A B : Finset G) := (K0 X Z + K1 X Z (sums A A)) * q0 X Z A B (sums A A)

def mainTerm (X Z A B : Finset G) := (K0 X Z)^2 / Real.sqrt A.card + Real.sqrt 2 * K0 X Z * e0 X Z A B

def gammaTerm (X Z A : Finset G) : ℝ := 2*(W X Z).card*(sums A A).card * (sigma X Z)^4

theorem loss_nonneg (X Z A B : Finset G) : 0 ≤ loss X Z A B :=
  mul_nonneg (add_nonneg (K0_nonneg _ _) (K1_nonneg _ _ _)) (q0_nonneg _ _ _ _ _)

theorem main_nonneg (X Z A B : Finset G) : 0 ≤ mainTerm X Z A B :=
  add_nonneg (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (K0_nonneg _ _)) (e0_nonneg _ _ _ _))

theorem gamma_nonneg (X Z A : Finset G) : 0 ≤ gammaTerm X Z A := by unfold gammaTerm; positivity

variable [LinearOrder G] [IsOrderedAddMonoid G]

theorem peak_subst {X Z A B : Finset G} (hc : C X = C Z) (hn : X.Nonempty) (ha : A.Nonempty)
    (hw : W X Z = A ∪ B) (hd : Disjoint A B) (he : e0 X Z A B < 1/2) :
    ∃ w : G, let P := paired (substMatrix X Z A (sums A A) w)
             A.card*(1/4-loss X Z A B) ≤ P.trace ∧
               Real.sqrt (frobSq P) ≤ A.card*(mainTerm X Z A B + loss X Z A B) := by
  obtain ⟨w,hw',hmin⟩ := first_large hc hn ha hw hd he
  let D := sums A A
  let T := orig X Z A w
  let N := substMatrix X Z A D w
  let p := (A.card:ℝ)
  have hp : 0 < p := by unfold p; exact_mod_cast card_pos.mpr ha
  have hp' := Real.sqrt_pos.2 hp
  obtain ⟨h1,h2⟩ := subst_error hc hn ha hw hd w
  obtain ⟨hf,ht⟩ := paired_error T N (K0_nonneg _ _) (K1_nonneg _ _ _)
    (mul_nonneg hp.le (q0_nonneg _ _ _ _ _)) (fun _ _ => conv_abs hc _ _)
    (subst_abs hc hn _ _ w) h1 h2
  have hy : (K0 X Z + K1 X Z D)*(p*q0 X Z A B D) = p*loss X Z A B := by
    unfold loss D; ring
  rw [hy] at hf ht
  refine ⟨w,?_⟩
  dsimp only
  constructor
  · rw [mul_sub,mul_one_div]
    exact (sub_le_sub (orig_trace X Z A w hw') le_rfl).trans ht
  · have hu : frobSq (paired T) ≤ (p*mainTerm X Z A B)^2 := by
      have hr : p*((K0 X Z)^2/Real.sqrt p) = Real.sqrt p*(K0 X Z)^2 := by
        rw [← mul_div_assoc,div_eq_iff hp'.ne']
        calc
          _ = (Real.sqrt p)^2 * (K0 X Z)^2 := by rw [Real.sq_sqrt hp.le]
          _ = _ := by ring
      unfold mainTerm
      rw [mul_add,hr,mul_left_comm p]
      exact orig_bound hc hn ha hw hd w hmin
    have h := matrix_add (paired T) (paired N - paired T)
      (mul_nonneg hp.le (main_nonneg _ _ _ _)) (mul_nonneg hp.le (loss_nonneg _ _ _ _)) hu hf
    rw [add_sub_cancel,← mul_add] at h
    exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (mul_nonneg hp.le
      (add_nonneg (main_nonneg _ _ _ _) (loss_nonneg _ _ _ _))))

theorem cut_finite {X Z A B : Finset G} (hc : C X = C Z) (hn : X.Nonempty) (ha : A.Nonempty)
    (hw : W X Z = A ∪ B) (hd : Disjoint A B) (he : e0 X Z A B < 1/2) (r : ℕ) (hr : 0 < r) :
    1/4 ≤ loss X Z A B + 2*Real.sqrt r*(mainTerm X Z A B + loss X Z A B) +
      gammaTerm X Z A / Real.sqrt r := by
  have hp : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
  obtain ⟨w,hl,hu⟩ := peak_subst hc hn ha hw hd he
  have h := (hl.trans (le_abs_self _)).trans (trace_subst hc A (sums A A) w r hr)
  have h' := h.trans (add_le_add (mul_le_mul_of_nonneg_left hu
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) le_rfl)
  apply le_of_mul_le_mul_left _ hp
  unfold gammaTerm
  simp only [div_eq_mul_inv] at h' ⊢
  linarith only [h']

end PhaseRecovery.Cut
#print axioms PhaseRecovery.Cut.peak_subst
#print axioms PhaseRecovery.Cut.cut_finite


