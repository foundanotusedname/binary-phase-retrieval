import Pilot.PhaseRecovery.Newton
import Pilot.PhaseRecovery.DirectEnergy

open Finset
namespace PhaseRecovery.Direct

def base (r : ℕ) := 3*r^3+1

def mark (r i : ℕ) := i + base r * (i^2 + base r * i^3)

def labels (r : ℕ) : Finset ℤ := (range r).image fun i => (mark r i : ℤ)

theorem mark_strict (r : ℕ) : StrictMono (mark r) := by
  intro a b hab
  unfold mark
  exact Nat.add_lt_add_of_lt_of_le hab (by gcongr)

theorem labels_size (r : ℕ) : (labels r).card = r := by
  have hinj : Function.Injective (fun i => (mark r i : ℤ)) := by
    intro x y he
    change (mark r x:ℤ) = (mark r y:ℤ) at he
    exact (mark_strict r).injective (Int.ofNat_injective he)
  rw [labels,card_image_of_injective _ hinj,card_range]

theorem label_bound (r : ℕ) (x : ℤ) (hx : x ∈ labels r) : 0 ≤ x ∧ x ≤ 21*(r:ℤ)^9 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hil := mem_range.mp hi
  have hr : 1 ≤ r := by omega
  have hb : base r ≤ 4*r^3 := by unfold base; nlinarith [Nat.one_le_pow 3 r hr]
  have hh : mark r i ≤ 21*r^9 := by
    calc
      _ ≤ mark r r := (mark_strict r).monotone hil.le
      _ ≤ r^9 + 4*r^3 * (r^6 + 4*r^3 * r^3) := by
        unfold mark
        exact Nat.add_le_add (show r ≤ r^9 from Nat.le_self_pow (by decide) _) (Nat.mul_le_mul hb
          (Nat.add_le_add (Nat.pow_le_pow_right hr (by decide : 2 ≤ 6)) (Nat.mul_le_mul_right _ hb)))
      _ = _ := by ring
  exact ⟨by positivity,by exact_mod_cast hh⟩

theorem mark_unpack (r a b c d e f : ℕ) (ha : a < r) (hb : b < r) (hc : c < r)
    (hd : d < r) (he : e < r) (hf : f < r)
    (hs : mark r a + mark r b + mark r c = mark r d + mark r e + mark r f) :
    a+b+c=d+e+f ∧ a^2+b^2+c^2=d^2+e^2+f^2 ∧ a^3+b^3+c^3=d^3+e^3+f^3 := by
  have hr : 1 ≤ r := by omega
  have h₁ : r ≤ r^3 := Nat.le_self_pow (by decide) _
  have h₂ : r^2 ≤ r^3 := Nat.pow_le_pow_right hr (by decide)
  have small (x y z : ℕ) (hx : x < r) (hy : y < r) (hz : z < r) :
      x+y+z < base r ∧ x^2+y^2+z^2 < base r := by
    have hx' := Nat.pow_le_pow_left hx.le 2
    have hy' := Nat.pow_le_pow_left hy.le 2
    have hz' := Nat.pow_le_pow_left hz.le 2
    unfold base
    omega
  have expand (x y z : ℕ) : mark r x + mark r y + mark r z =
      (x+y+z)+base r*((x^2+y^2+z^2)+base r*(x^3+y^3+z^3)) := by unfold mark; ring
  rw [expand,expand] at hs
  have h := small a b c ha hb hc
  have g := small d e f hd he hf
  obtain ⟨h1,h23⟩ := Switch.unpack_digit h.1 g.1 hs
  exact ⟨h1,Switch.unpack_digit h.2 g.2 h23⟩

private theorem pair_perm (a b c d : ℕ) (h₁ : a+b=c+d) (h₂ : a^2+b^2=c^2+d^2) :
    [a,b].Perm [c,d] := by
  have h : (a:ℤ)+(b:ℤ)=(c:ℤ)+(d:ℤ) := by exact_mod_cast h₁
  have j : (a:ℤ)^2+(b:ℤ)^2=(c:ℤ)^2+(d:ℤ)^2 := by exact_mod_cast h₂
  have z : ( (a:ℤ)-c ) * ( (a:ℤ)-d ) = 0 := by
    have k : 2 * (((a:ℤ)-c)*((a:ℤ)-d)) = 0 := by
      linear_combination ((a:ℤ)-b-c-d)*h + j
    exact (mul_eq_zero.mp k).resolve_left (by decide)
  rcases mul_eq_zero.mp z with e|e
  · have eq : a = c := by omega
    have eq' : b = d := by omega
    subst c
    subst d
    exact List.Perm.refl _
  · have eq : a = d := by omega
    have eq' : b = c := by omega
    subst c
    subst d
    exact List.Perm.swap _ _ _

theorem mark_perm (r a b c d e f : ℕ) (ha : a < r) (hb : b < r) (hc : c < r)
    (hd : d < r) (he : e < r) (hf : f < r)
    (hs : mark r a + mark r b + mark r c = mark r d + mark r e + mark r f) :
    [a,b,c].Perm [d,e,f] := by
  obtain ⟨h₁,h₂,h₃⟩ := mark_unpack r a b c d e f ha hb hc hd he hf hs
  rcases Switch.newton_hit a b c d e f h₁ h₂ h₃ with h|h|h
  · subst d
    exact List.Perm.cons a (pair_perm b c e f (by omega) (by omega))
  · subst e
    exact (List.Perm.cons a (pair_perm b c d f (by omega) (by omega))).trans (List.Perm.swap _ _ _)
  · subst f
    have h' := List.Perm.cons a (pair_perm b c d e (by omega) (by omega))
    exact (h'.trans (List.Perm.swap _ _ _)).trans (List.Perm.cons d (List.Perm.swap _ _ _))

end PhaseRecovery.Direct
#print axioms PhaseRecovery.Direct.label_bound
#print axioms PhaseRecovery.Direct.mark_perm
