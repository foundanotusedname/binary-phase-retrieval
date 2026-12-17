import Pilot.PhaseRecovery.CyclicEnergy
import Pilot.PhaseRecovery.Uniqueness

namespace PhaseRecovery.Switch

variable (s : ℕ)

theorem period_parity : modulus s * s % 2 = s % 2 := by
  rw [modulus,add_mul,one_mul,show 8*s*top s*s = (4*s*top s*s)*2 by ring]
  omega

theorem period_ge : s ≤ modulus s * s := Nat.le_mul_of_pos_left _ (by unfold modulus; omega)

theorem top_polynomial : top s = 1 + 7*(s^2+1)^4 + 49*(s^2+1)^8 + 343*(s^2+1)^12 := by
  unfold top weight radix
  ring

theorem period_polynomial (hs : 2 ≤ s) : modulus s*s ≤ 3201*(2*s^2+s)^13 := by
  let n := 2*s^2+s
  have hn : 0 < n := by unfold n; omega
  have hsn : s^2+1 ≤ n := by unfold n; omega
  have bound (k : ℕ) (hk : k ≤ 12) : (s^2+1)^k ≤ n^12 :=
    (Nat.pow_le_pow_left hsn _).trans (Nat.pow_le_pow_right hn hk)
  have htop : top s ≤ 400*n^12 := by
    rw [top_polynomial]
    have h₀ : 0 < n^12 := pow_pos hn _
    have h₁ := bound 4 (by decide)
    have h₂ := bound 8 (by decide)
    have h₃ := bound 12 (by decide)
    omega
  have hh : s ≤ n^13 := (show s ≤ n by unfold n; omega).trans
    (by simpa only [pow_one] using (Nat.pow_le_pow_right hn (by decide : 1 ≤ 13)))
  calc
    _ = 8*(s^2)*top s+s := by unfold modulus; ring
    _ ≤ 8*n*(400*n^12)+n^13 := Nat.add_le_add (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (by omega)) htop) hh
    _ = 3201*n^13 := by ring

variable [NeZero s]

theorem growth_upper (hs : 2 ≤ s) : M (cyclicX s) ≤ 127*s^5 := by
  have h := (cyclic_exact s hs).2.2.2.2
  have h₂ := Nat.pow_le_pow_right (show 0 < s by omega) (show 2 ≤ 3 by decide)
  omega

theorem growth_squared (hs : 2 ≤ s) :
    (cyclicX s).card^5 < 256^2 * M (cyclicX s)^2 ∧
    M (cyclicX s)^2 ≤ 127^2 * (cyclicX s).card^5 := by
  obtain ⟨hc,he,hd,_⟩ := cyclic_exact s hs
  constructor
  · by_contra! h
    have h' := uniqueness_15A (cyclicY s) (cyclicX s) he.symm
    rw [M_congr he.symm,same_size he.symm] at h'
    exact hd (h' h)
  · rw [hc]
    calc
      _ ≤ (127*s^5)^2 := Nat.pow_le_pow_left (growth_upper s hs) _
      _ = 127^2*(s^2)^5 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem cyclic_family (N r : ℕ) :
    ∃ p : ℕ, ∃ A B : Finset (ZMod p), N < A.card ∧ N < p ∧ p % 2 = r % 2 ∧
      p ≤ 3201*A.card^13 ∧ C A = C B ∧ ¬ Congruent B A ∧
      A.card^5 < 256^2 * M A^2 ∧ M A^2 ≤ 127^2 * A.card^5 := by
  let u := 2*(N+1)+r
  have hu : 2 ≤ u := by unfold u; omega
  have hN : N < u := by unfold u; omega
  letI : NeZero u := ⟨by omega⟩
  obtain ⟨hc,he,hd,_⟩ := cyclic_exact u hu
  refine ⟨modulus u*u,cyclicX u,cyclicY u,?_,hN.trans_le (period_ge u),?_,?_,he,hd,
    growth_squared u hu⟩
  · rw [hc]; omega
  · rw [period_parity]; unfold u; omega
  · rw [hc]; exact period_polynomial u hu

end PhaseRecovery.Switch
#print axioms PhaseRecovery.Switch.cyclic_family

