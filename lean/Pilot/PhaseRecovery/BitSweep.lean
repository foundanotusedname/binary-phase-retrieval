import Pilot.PhaseRecovery.BitUpdate

open Matrix Finset
namespace PhaseRecovery.Bits
open Elim
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι]

def checkBits (w : ℕ) (a : κ → ι → Signed) (c : κ → Signed) (u : BitState ι κ)
    (cols : List ι) (z : κ × ι) : Bool × ℕ :=
  let r := rowBits w a c u cols z.1 (some z.2)
  (decide (u.sel z.2 = none) && !blank r.1.2,r.2 + w + 2)

def searchBits {α : Type*} (test : α → Bool × ℕ) : List α → Option α × ℕ
  | [] => (none,0)
  | z::zs =>
    let r := test z
    if r.1 then (some z,r.2) else
      let t := searchBits test zs
      (t.1,r.2+t.2)

theorem searchBits_spec {α : Type*} {test : α → Bool × ℕ} {f : α → Bool} {q : ℕ}
    (ht : ∀ z, (test z).1 = f z ∧ (test z).2 ≤ q) (order : List α) :
    (searchBits test order).1 = order.find? f ∧ (searchBits test order).2 ≤ probes f order * q := by
  induction order with
  | nil => simp [searchBits,probes]
  | cons z zs ih =>
    rw [searchBits,List.find?_cons,probes,(ht z).1]
    cases hz : f z
    · simp only [Bool.false_eq_true,if_false,Nat.add_mul,Nat.one_mul]
      exact ⟨ih.1,(Nat.add_le_add (ht z).2 ih.2).trans_eq (Nat.add_comm _ _)⟩
    · simp only [if_true,one_mul]
      exact ⟨trivial,(ht z).2⟩

def sweepBits (w : ℕ) (a : κ → ι → Signed) (c : κ → Signed)
    (cols : List ι) (order : List (κ × ι)) : ℕ → BitState ι κ → BitState ι κ × ℕ
  | 0,u => (u,0)
  | n+1,u =>
    let s := searchBits (checkBits w a c u cols) order
    match s.1 with
    | none => (u,s.2)
    | some z =>
      let v := nextBits w a c u cols z.1 z.2
      let t := sweepBits w a c cols order n v.1
      (t.1,s.2+v.2+t.2)

variable {A : Matrix κ ι ℤ} {b : κ → ℤ} {t : State ι κ} {B : ℕ}
  {u : BitState ι κ} {cols : List ι}
local notation "N" => Fintype.card ι
local notation "W" => precision (Fintype.card ι) B

theorem checkBits_spec (h : Valid A b t) (hb : 1 ≤ B) (ha : ∀ p i, |A p i| ≤ (B:ℤ))
    (hc : ∀ p, |b p| ≤ (B:ℤ)) (hu : Encodes W u t) (hi : cols.Nodup) (he : cols.toFinset = univ)
    (z : κ × ι) :
    let r := checkBits W (packedRow W A) (packedRhs W b) u cols z
    r.1 = good A b t z ∧ r.2 ≤ (rowOps N+3)*unitCost W := by
  have hr := rowBits_spec h hb ha hc hu hi he z.1 (some z.2)
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp only [checkBits,good,Bool.and_eq_true,decide_eq_true_eq,hu.1,Bool.not_eq_true',
      Bool.eq_false_iff,zero_test,hr.1,ne_eq]
  · rw [Nat.add_mul]
    have hh : W+2 ≤ 3*unitCost W := by unfold unitCost; nlinarith
    exact (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add hr.2.2 hh)

set_option maxHeartbeats 800000 in
theorem sweepBits_spec (hb : 1 ≤ B) (ha : ∀ p i, |A p i| ≤ (B:ℤ))
    (hc : ∀ p, |b p| ≤ (B:ℤ)) (hi : cols.Nodup) (he : cols.toFinset = univ)
    (order : List (κ × ι)) (fuel : ℕ) (h : Valid A b t) (hu : Encodes W u t) :
    let r := sweepBits W (packedRow W A) (packedRhs W b) cols order fuel u
    Encodes W r.1 (sweep A b order fuel t) ∧ r.2 ≤ (metered A b order fuel t).2 * unitCost W := by
  induction fuel generalizing t u with
  | zero => exact ⟨hu,Nat.zero_le _⟩
  | succ fuel ih =>
    obtain ⟨hs,hq⟩ := searchBits_spec (checkBits_spec h hb ha hc hu hi he) order
    rw [← Nat.mul_assoc] at hq
    dsimp only
    rw [sweepBits,sweep,metered]
    dsimp only
    rw [hs]
    cases hz : order.find? (good A b t) with
    | none => exact ⟨hu,hq⟩
    | some z =>
      have found := List.find?_some hz
      have hv : t.sel z.2 = none ∧ res A b t z.1 (some z.2) ≠ 0 :=
        of_decide_eq_true found
      obtain ⟨hv',hx⟩ := nextBits_spec h hb ha hc hu hi he z.1 z.2 hv.1 hv.2
      obtain ⟨hu',ht⟩ := ih (valid_step h _ _ hv.1 hv.2) hv'
      refine ⟨hu',?_⟩
      dsimp only
      rw [Nat.add_mul,Nat.add_mul]
      exact Nat.add_le_add (Nat.add_le_add hq hx) ht

def initialBits (ι κ : Type*) [DecidableEq ι] (w : ℕ) : BitState ι κ :=
  ⟨fun _ => none,pack w 1,fun k i => pack w (if k = some i then 1 else 0)⟩

theorem eliminate_bits (A : Matrix κ ι ℤ) (b : κ → ℤ) (hb : 1 ≤ B)
    (ha : ∀ p i, |A p i| ≤ (B:ℤ)) (hc : ∀ p, |b p| ≤ (B:ℤ))
    (hi : cols.Nodup) (he : cols.toFinset = univ) (order : List (κ × ι)) :
    let r := sweepBits W (packedRow W A) (packedRhs W b) cols order N (initialBits ι κ W)
    Encodes W r.1 (Elim.reduce A b order) ∧ r.2 ≤ 20 * sweepCharge A b order B := by
  have h := start A b
  obtain ⟨hd,ht,_⟩ := operands h hb ha hc
  have hu : Encodes W (initialBits ι κ W) (initial ι κ) :=
    ⟨rfl,represents_literal hd,fun k i => represents_literal (ht k i)⟩
  obtain ⟨hr,hq⟩ := sweepBits_spec hb ha hc hi he order N h hu
  exact ⟨hr,hq.trans_eq (by unfold unitCost sweepCharge; ring)⟩

end PhaseRecovery.Bits
#print axioms PhaseRecovery.Bits.checkBits_spec
#print axioms PhaseRecovery.Bits.sweepBits_spec
#print axioms PhaseRecovery.Bits.eliminate_bits
