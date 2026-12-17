import Pilot.PhaseRecovery.SignedBits

open Matrix Finset
namespace PhaseRecovery.Bits
open Elim

theorem pack_fits {n B : ℕ} {z : ℤ} (h : Fits n B z) :
    readInt (pack (precision n B) z) = z ∧ (pack (precision n B) z).2.length = precision n B := by
  apply pack_spec
  rw [Nat.size_le]
  rw [Fits,← Int.natCast_natAbs] at h
  exact_mod_cast h

def exactBits (w : ℕ) (d x : ℤ) := signedDivide (pack w d) (pack w x)

theorem exactBits_spec {n B : ℕ} {x d : ℤ} (hx : Fits n B x) (hd : Fits n B d)
    (hne : d ≠ 0) (he : d ∣ x) :
    readInt (exactBits (precision n B) d x).1 = x/d ∧
      (exactBits (precision n B) d x).2 ≤ 4*(2*precision n B+1)^2 := by
  obtain ⟨hx',hl⟩ := pack_fits hx
  obtain ⟨hd',hk⟩ := pack_fits hd
  have ht := signedDivide_spec (pack (precision n B) d) (pack (precision n B) x)
    (by rwa [hd']) (by rwa [hd',hx'])
  simpa only [hd',hx',hl,hk,exactBits,two_mul] using ht

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

def pivotBits (A : Matrix κ ι ℤ) (b : κ → ℤ) (t : State ι κ) (p : κ) (j : ι)
    (k : Option ι) (i : ι) (B : ℕ) :=
  exactBits (precision (Fintype.card ι) B) t.den (raw A b t p j k i)

theorem pivotBits_spec {A : Matrix κ ι ℤ} {b : κ → ℤ} {t : State ι κ}
    (h : Valid A b t) {B : ℕ} (hb : 1 ≤ B) (ha : ∀ p i, |A p i| ≤ (B:ℤ))
    (hc : ∀ p, |b p| ≤ (B:ℤ)) (p : κ) (j : ι) (hj : t.sel j = none)
    (hn : res A b t p (some j) ≠ 0) (k : Option ι) (i : ι) :
    readInt (pivotBits A b t p j k i B).1 = (advance A b t p j).tab k i ∧
      (pivotBits A b t p j k i B).2 ≤ 4*(2*precision (Fintype.card ι) B+1)^2 := by
  obtain ⟨hd,_,hrow⟩ := operands h hb ha hc
  have hx := (hrow p k).2.2.2.2 j i
  have he : t.den ∣ raw A b t p j k i := by
    rw [exact_step h p j hj hn k,Pi.smul_apply,smul_eq_mul]
    exact dvd_mul_right _ _
  exact exactBits_spec hx hd h.1 he

theorem all_pivot_bits {A : Matrix κ ι ℤ} {b : κ → ℤ} {t : State ι κ}
    (h : Valid A b t) {B : ℕ} (hb : 1 ≤ B) (ha : ∀ p i, |A p i| ≤ (B:ℤ))
    (hc : ∀ p, |b p| ≤ (B:ℤ)) (p : κ) (j : ι) (hj : t.sel j = none)
    (hn : res A b t p (some j) ≠ 0) :
    (fun k i => readInt (pivotBits A b t p j k i B).1) = (advance A b t p j).tab ∧
    (∑ k : Option ι, ∑ i : ι, (pivotBits A b t p j k i B).2) ≤
      (Fintype.card ι+1)*Fintype.card ι * (4*(2*precision (Fintype.card ι) B+1)^2) := by
  have hh := pivotBits_spec h hb ha hc p j hj hn
  refine ⟨funext fun k => funext fun i => (hh k i).1,?_⟩
  refine le_trans (sum_le_sum (fun k _ => sum_le_sum (fun i _ => (hh k i).2))) ?_
  simp only [sum_const,card_univ,Fintype.card_option,smul_eq_mul,mul_assoc,le_refl]

end PhaseRecovery.Bits
#print axioms PhaseRecovery.Bits.pivotBits_spec
#print axioms PhaseRecovery.Bits.all_pivot_bits
