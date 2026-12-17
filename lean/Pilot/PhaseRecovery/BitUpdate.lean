import Pilot.PhaseRecovery.BitRows

open Matrix Finset
namespace PhaseRecovery.Bits
open Elim
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι]

def entryBits (w : ℕ) (a : κ → ι → Signed) (c : κ → Signed) (u : BitState ι κ)
    (cols : List ι) (p : κ) (j : ι) (k : Option ι) (i : ι) : Word :=
  let r := rowBits w a c u cols p
  wordDiv (u.den,0) (wordSub w (wordMul w (r (some j)) (u.tab k i,0))
    (wordMul w (r k) (u.tab (some j) i,0)))

def nextBits (w : ℕ) (a : κ → ι → Signed) (c : κ → Signed) (u : BitState ι κ)
    (cols : List ι) (p : κ) (j : ι) : BitState ι κ × ℕ :=
  let d := rowBits w a c u cols p (some j)
  let v := entryBits w a c u cols p j
  (⟨Function.update u.sel j (some p),d.1,fun k i => (v k i).1⟩,
    d.2+Fintype.card ι+(∑ k : Option ι, ∑ i : ι, (v k i).2))

variable {A : Matrix κ ι ℤ} {b : κ → ℤ} {t : State ι κ} {B : ℕ}
  {u : BitState ι κ} {cols : List ι}
local notation "N" => Fintype.card ι
local notation "W" => precision (Fintype.card ι) B

theorem entryBits_spec (h : Valid A b t) (hb : 1 ≤ B) (ha : ∀ p i, |A p i| ≤ (B:ℤ))
    (hc : ∀ p, |b p| ≤ (B:ℤ)) (hu : Encodes W u t) (hi : cols.Nodup) (he : cols.toFinset = univ)
    (p : κ) (j : ι) (hj : t.sel j = none) (hn : res A b t p (some j) ≠ 0) (k : Option ι) (i : ι) :
    Represents W (entryBits W (packedRow W A) (packedRhs W b) u cols p j k i)
      ((advance A b t p j).tab k i) (2*rowOps N+4) := by
  have hr := rowBits_spec h hb ha hc hu hi he p
  have hs := (operands h hb ha hc).2.2 p
  have hm := represents_mul (hr (some j)) (hu.2.2 k i) ((hs (some j)).2.2.2.1 k i)
  have hl := represents_mul (hr k) (hu.2.2 (some j) i) ((hs k).2.2.2.1 (some j) i)
  have hx := (hs k).2.2.2.2 j i
  have he' : t.den ∣ raw A b t p j k i := by
    rw [exact_step h p j hj hn k,Pi.smul_apply,smul_eq_mul]
    exact dvd_mul_right _ _
  rw [show 2*rowOps N+4 = 0+((rowOps N+0+1)+(rowOps N+0+1)+1)+1 by omega]
  exact represents_div hu.2.1 (represents_sub hm hl hx) h.1 he'

theorem reset_cost {w m : ℕ} {x : Word} {z : ℤ} (h : Represents w x z m) :
    Represents w (x.1,0) z 0 := ⟨h.1,h.2.1,Nat.zero_le _⟩

theorem nextBits_spec (h : Valid A b t) (hb : 1 ≤ B) (ha : ∀ p i, |A p i| ≤ (B:ℤ))
    (hc : ∀ p, |b p| ≤ (B:ℤ)) (hu : Encodes W u t) (hi : cols.Nodup) (he : cols.toFinset = univ)
    (p : κ) (j : ι) (hj : t.sel j = none) (hn : res A b t p (some j) ≠ 0) :
    let v := nextBits W (packedRow W A) (packedRhs W b) u cols p j
    Encodes W v.1 (advance A b t p j) ∧ v.2 ≤ pivotOps N * unitCost W := by
  let r := entryBits W (packedRow W A) (packedRhs W b) u cols p j
  have hd := rowBits_spec h hb ha hc hu hi he p (some j)
  have hv := entryBits_spec h hb ha hc hu hi he p j hj hn
  have hh : (∑ k : Option ι, ∑ i : ι, (r k i).2) ≤ (N+1)*(N*((2*rowOps N+4)*unitCost W)) := by
    refine le_trans (sum_le_sum (fun k _ => sum_le_sum (fun i _ => (hv k i).2.2))) ?_
    simp only [sum_const,card_univ,Fintype.card_option,smul_eq_mul,le_refl]
  refine ⟨⟨?_,reset_cost hd,fun k i => reset_cost (hv k i)⟩,?_⟩
  · change Function.update u.sel j (some p) = Function.update t.sel j (some p)
    rw [hu.1]
  · have hu' : N ≤ N*unitCost W := Nat.le_mul_of_pos_right _ (by unfold unitCost; positivity)
    exact (Nat.add_le_add (Nat.add_le_add hd.2.2 hu') hh).trans_eq (by unfold pivotOps; ring)

end PhaseRecovery.Bits
#print axioms PhaseRecovery.Bits.entryBits_spec
#print axioms PhaseRecovery.Bits.nextBits_spec
