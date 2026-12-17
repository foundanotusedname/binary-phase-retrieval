
import Pilot.PhaseRecovery.NewtonIdentity
import Mathlib.Algebra.BigOperators.Group.List.Basic
namespace PhaseRecovery.Switch

def digit (k : ℕ) (l : List ℕ) : ℕ := (l.map (fun i => (i+1)^k)).sum

theorem digit_cons (k i : ℕ) (l : List ℕ) : digit k (i::l) = (i+1)^k + digit k l := by
  simp [digit]

theorem digit_perm {u v : List ℕ} (h : u.Perm v) (k : ℕ) : digit k u = digit k v :=
  (h.map (fun i => (i+1)^k)).sum_eq

def firstIndex : List ℕ → ℕ
  | [] => 0
  | i::_ => i+1

theorem digit_pad (u : List ℕ) (h : u.length ≤ 3) (k : ℕ) (hk : k ≠ 0) :
    digit k u = (firstIndex u)^k + (firstIndex u.tail)^k + (firstIndex u.tail.tail)^k := by
  cases u with
  | nil => simp only [digit,List.map_nil,List.sum_nil,List.tail_nil,firstIndex,zero_pow hk,add_zero]
  | cons a l =>
    cases l with
    | nil => simp only [digit,List.map_nil,List.map_cons,List.sum_nil,List.sum_cons,List.tail_nil,
        List.tail_cons,firstIndex,zero_pow hk,add_zero]
    | cons b l =>
      cases l with
      | nil => simp only [digit,List.map_nil,List.map_cons,List.sum_nil,List.sum_cons,
          List.tail_cons,firstIndex,zero_pow hk,add_zero]
      | cons c l =>
        have hl : l.length = 0 := by simp only [List.length_cons] at h; omega
        have he := List.length_eq_zero_iff.mp hl
        subst l
        simp only [digit,List.map_nil,List.map_cons,List.sum_nil,List.sum_cons,
          List.tail_cons,firstIndex,add_zero,add_assoc]

theorem index_mem {u : List ℕ} {a : ℕ} (h : a+1 = firstIndex u) : a ∈ u := by
  cases u with
  | nil => exact False.elim (Nat.succ_ne_zero _ h)
  | cons b l => exact List.mem_cons.mpr (.inl (Nat.succ.inj h))

theorem digit_hit (a : ℕ) (u v : List ℕ) (hu : u.length ≤ 2) (hv : v.length = u.length+1)
    (h₁ : digit 1 (a::u) = digit 1 v) (h₂ : digit 2 (a::u) = digit 2 v)
    (h₃ : digit 3 (a::u) = digit 3 v) : a ∈ v := by
  have h : (a::u).length ≤ 3 := Nat.succ_le_succ hu
  have h' : v.length ≤ 3 := le_trans hv.le h
  rw [digit_pad _ h 1 (by decide), digit_pad _ h' 1 (by decide)] at h₁
  rw [digit_pad _ h 2 (by decide), digit_pad _ h' 2 (by decide)] at h₂
  rw [digit_pad _ h 3 (by decide), digit_pad _ h' 3 (by decide)] at h₃
  simp only [pow_one] at h₁
  rcases newton_hit _ _ _ _ _ _ h₁ h₂ h₃ with he | he | he
  · exact index_mem (a := a) (u := v) he
  · exact List.mem_of_mem_tail (index_mem (a := a) (u := v.tail) he)
  · exact List.mem_of_mem_tail (List.mem_of_mem_tail (index_mem (a := a) (u := v.tail.tail) he))

theorem digit_injective (u v : List ℕ) (hu : u.length ≤ 3) (hv : v.length = u.length)
    (h₁ : digit 1 u = digit 1 v) (h₂ : digit 2 u = digit 2 v)
    (h₃ : digit 3 u = digit 3 v) : u.Perm v := by
  induction u generalizing v with
  | nil =>
    have he : v = [] := List.length_eq_zero_iff.mp hv
    subst v; exact List.Perm.refl _
  | cons a u ih =>
    simp only [List.length_cons] at hu hv
    have hx := digit_hit a u v (Nat.le_of_succ_le_succ hu) hv h₁ h₂ h₃
    have hp := List.perm_cons_erase hx
    have tail (k : ℕ) (h : digit k (a::u) = digit k v) : digit k u = digit k (v.erase a) := by
      have e := h.trans (digit_perm hp k)
      rw [digit_cons,digit_cons] at e
      exact Nat.add_left_cancel e
    have hl := hp.length_eq
    rw [List.length_cons] at hl
    exact (List.Perm.cons a (ih _ (Nat.le_trans (Nat.le_succ _) hu) (Nat.succ.inj (hl.symm.trans hv)) (tail 1 h₁) (tail 2 h₂) (tail 3 h₃))).trans hp.symm


end PhaseRecovery.Switch
#print axioms PhaseRecovery.Switch.digit_injective


