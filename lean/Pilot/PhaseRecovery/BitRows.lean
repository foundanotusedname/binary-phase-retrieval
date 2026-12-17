import Pilot.PhaseRecovery.BitOps

open Matrix Finset
namespace PhaseRecovery.Bits
open Elim
variable {ι κ : Type*} [DecidableEq ι]

/-- Columns are read in the supplied order. Only the magnitudes and sign bits
    of the data are passed to the arithmetic instructions. -/
def dotBits (w : ℕ) (a x : ι → Signed) : List ι → Word
  | [] => literal w 0
  | i::cols => wordAdd w (wordMul w (a i,0) (x i,0)) (dotBits w a x cols)

set_option maxHeartbeats 1000000 in
theorem dotBits_spec {w : ℕ} {a x : ι → Signed} {A X : ι → ℤ}
    (ha : ∀ i, Represents w (a i,0) (A i) 0) (hx : ∀ i, Represents w (x i,0) (X i) 0)
    (hs : ∀ S : Finset ι, |∑ i ∈ S, A i * X i| < (2:ℤ)^w) (cols : List ι) (hi : cols.Nodup) :
    Represents w (dotBits w a x cols) (∑ i ∈ cols.toFinset, A i * X i) (2*cols.length) := by
  induction cols with
  | nil =>
    simp only [dotBits,List.toFinset_nil,sum_empty,List.length_nil,mul_zero]
    exact represents_literal (by rw [abs_zero]; positivity)
  | cons i cols ih =>
    obtain ⟨hne,hn⟩ := List.nodup_cons.mp hi
    have hp : |A i * X i| < (2:ℤ)^w := by simpa only [sum_singleton] using hs {i}
    have hh := hs (i::cols).toFinset
    rw [List.toFinset_cons,sum_insert (by simpa using hne)] at hh
    rw [dotBits,List.toFinset_cons,sum_insert (by simpa using hne),List.length_cons,
      show 2*(cols.length+1) = (0+0+1)+(2*cols.length)+1 by omega]
    have ht := represents_mul (ha i) (hx i) hp
    have hr := represents_add ht (ih hn) hh
    exact hr

structure BitState (ι κ : Type*) where
  sel : ι → Option κ
  den : Signed
  tab : Option ι → ι → Signed

def Encodes (w : ℕ) (u : BitState ι κ) (t : State ι κ) : Prop :=
  u.sel = t.sel ∧ Represents w (u.den,0) t.den 0 ∧
  ∀ k i, Represents w (u.tab k i,0) (t.tab k i) 0

def rowBits (w : ℕ) (a : κ → ι → Signed) (c : κ → Signed) (u : BitState ι κ)
    (cols : List ι) (p : κ) (k : Option ι) : Word :=
  wordSub w (dotBits w (a p) (u.tab k) cols)
    (wordMul w (u.den,0) ((if k = none then c p else pack w 0),0))

variable [Fintype ι] [DecidableEq κ]

theorem input_fits {B : ℕ} {z : ℤ} (n : ℕ) (h : |z| ≤ (B:ℤ)) : Fits n B z := by
  have hp : (B:ℤ) < (2:ℤ)^B.size := by exact_mod_cast Nat.lt_size_self B
  exact h.trans_lt (hp.trans_le (pow_le_pow_right₀ (by norm_num) (by unfold precision; omega)))

variable {A : Matrix κ ι ℤ} {b : κ → ℤ} {t : State ι κ} {B : ℕ}
  {u : BitState ι κ} {cols : List ι}

abbrev packedRow (w : ℕ) (A : Matrix κ ι ℤ) : κ → ι → Signed := fun p i => pack w (A p i)
abbrev packedRhs (w : ℕ) (b : κ → ℤ) : κ → Signed := fun p => pack w (b p)

local notation "N" => Fintype.card ι
local notation "W" => precision (Fintype.card ι) B

set_option maxHeartbeats 1000000 in
theorem rowBits_spec (h : Valid A b t) (hb : 1 ≤ B) (ha : ∀ p i, |A p i| ≤ (B:ℤ))
    (hc : ∀ p, |b p| ≤ (B:ℤ)) (hu : Encodes W u t) (hi : cols.Nodup) (he : cols.toFinset = univ)
    (p : κ) (k : Option ι) :
    Represents W (rowBits W (packedRow W A) (packedRhs W b) u cols p k) (res A b t p k) (rowOps N) := by
  obtain ⟨hr,hd,hs,_⟩ := (operands h hb ha hc).2.2 p k
  have hh := dotBits_spec (a := packedRow W A p) (A := A p) (fun i => represents_literal (input_fits N (ha p i)))
    (hu.2.2 k) hs cols hi
  have hl : cols.length = N := by rw [← List.toFinset_card_of_nodup hi,he,card_univ]
  rw [he,hl] at hh
  have hx : Represents W ((if k = none then packedRhs W b p else pack W 0),0)
      (if k = none then b p else 0) 0 := by
    split
    · exact represents_literal (input_fits N (hc p))
    · exact represents_literal (by rw [abs_zero]; positivity)
  have hf : |t.den * (if k = none then b p else 0)| < (2:ℤ)^W := by
    split
    · exact hd
    · rw [mul_zero,abs_zero]; positivity
  rw [show rowOps N = 2*N+(0+0+1)+1 by unfold rowOps; omega]
  have hm := represents_mul hu.2.1 hx hf
  have hres := represents_sub hh hm hr
  exact hres

end PhaseRecovery.Bits
#print axioms PhaseRecovery.Bits.dotBits_spec
#print axioms PhaseRecovery.Bits.rowBits_spec
