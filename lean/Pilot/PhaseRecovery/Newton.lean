import Pilot.PhaseRecovery.Digit
import Pilot.PhaseRecovery.Labels
namespace PhaseRecovery.Switch
def packed (s : ℕ) (u : List ℕ) := (u.map (fun i => weight s (i+1))).sum

theorem packed_expand (s : ℕ) (u : List ℕ) :
    packed s u = u.length + radix s * (digit 1 u + radix s * (digit 2 u + radix s * digit 3 u)) := by
  induction u with
  | nil => simp [packed,digit]
  | cons a u ih =>
    have hh : packed s (a::u) = weight s (a+1) + packed s u := by simp [packed]
    rw [hh,ih,weight,List.length_cons,digit_cons,digit_cons,digit_cons]
    ring

theorem packed_bound (s : ℕ) (u : List ℕ) (h : ∀ i ∈ u, i ≤ s^2) :
    packed s u ≤ u.length * top s := by
  induction u with
  | nil => simp [packed]
  | cons a u ih =>
    have hh : packed s (a::u) = weight s (a+1) + packed s u := by simp [packed]
    rw [hh,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))
      (weight_le (h a (List.mem_cons_self ..)))

theorem digit_bound (s : ℕ) (u : List ℕ) (h : ∀ i ∈ u, i ≤ s^2) (k : ℕ) (hk : k ≤ 3) :
    digit k u ≤ u.length * (s^2+1)^3 := by
  induction u with
  | nil => simp [digit]
  | cons a u ih =>
    rw [digit_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih fun i hi => h i (List.mem_cons_of_mem _ hi))
      ((Nat.pow_le_pow_left (Nat.add_le_add_right (h a (List.mem_cons_self ..)) 1) k).trans
        (Nat.pow_le_pow_right (by omega) hk))

theorem unpack_digit {q a b c d : ℕ} (ha : a < q) (hb : b < q)
    (he : a+q*c = b+q*d) : a=b ∧ c=d := by
  have h := congrArg (fun x => x%q) he
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at h
  subst b
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (Nat.add_left_cancel he)⟩

theorem six_cancel {s : ℕ} (hs : 2 ≤ s) (u v : List ℕ)
    (hu : ∀ i ∈ u, i ≤ s^2) (hv : ∀ i ∈ v, i ≤ s^2) (hlen : u.length+v.length ≤ 6)
    (he : (u.map (label s)).sum = (v.map (label s)).sum) : u.Perm v := by
  have cast_pack (l : List ℕ) : (packed s l : ZMod (modulus s)) = (l.map (label s)).sum := by
    induction l with
    | nil => simp [packed]
    | cons a l ih =>
      have hh : packed s (a::l) = weight s (a+1) + packed s l := by simp [packed]
      rw [hh,Nat.cast_add,ih,List.map_cons,List.sum_cons]; rfl
  rw [← cast_pack,← cast_pack] at he
  have hlu : u.length ≤ 6 := (Nat.le_add_right _ _).trans hlen
  have hlv : v.length ≤ 6 := (Nat.le_add_left _ _).trans hlen
  have hp := lift_mod hs ((packed_bound s u hu).trans (Nat.mul_le_mul_right _ hlu))
    ((packed_bound s v hv).trans (Nat.mul_le_mul_right _ hlv)) he
  rw [packed_expand,packed_expand] at hp
  have hq : 6 < radix s := by
    unfold radix
    have : 0 < (s^2+1)^3 := by positivity
    omega
  have small (l : List ℕ) (hl : ∀ i ∈ l, i ≤ s^2) (hc : l.length ≤ 6) (k : ℕ) (hk : k ≤ 3) :
      digit k l < radix s :=
    (digit_bound s l hl k hk).trans_lt (Nat.mul_lt_mul_of_pos_right (by omega : l.length < 7)
      (show 0 < (s^2+1)^3 by positivity))
  obtain ⟨hl,hp⟩ := unpack_digit (hlu.trans_lt hq) (hlv.trans_lt hq) hp
  obtain ⟨h₁,hp⟩ := unpack_digit (small u hu hlu 1 (by decide))
    (small v hv hlv 1 (by decide)) hp
  obtain ⟨h₂,h₃⟩ := unpack_digit (small u hu hlu 2 (by decide))
    (small v hv hlv 2 (by decide)) hp
  exact digit_injective u v (by rw [← hl] at hlen; exact Nat.le_of_mul_le_mul_left (by rw [two_mul]; exact hlen) (by decide : 0 < 2)) hl.symm h₁ h₂ h₃

end PhaseRecovery.Switch
#print axioms PhaseRecovery.Switch.six_cancel


