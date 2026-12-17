import Pilot.PhaseRecovery.Sidon
import Pilot.PhaseRecovery.DirectSplit

open Finset
namespace PhaseRecovery.Direct

/-- A family with the exact product of the two permutation energies. -/
theorem exact_family (r s : ℕ) (hr : 3 ≤ r) (hs : 3 ≤ s) :
    ∃ U V : Finset ℤ, U.card = r ∧ V.card = s ∧ Unique U V ∧
      ¬ Congruent (plus U V) (minus U V) ∧ C (plus U V) = C (minus U V) ∧
      (plus U V).card = r*s ∧
      (M (plus U V):ℝ) + diag3 ((r:ℝ)*s) = diag3 r * diag3 s := by
  let L := 21*(r:ℤ)^9
  let q := 3*L+1
  let U := scaled r 1
  let V := scaled s q
  have hq : 0 < q := by unfold q L; positivity
  have hu : U.card = r := scaled_size r (by decide : (0:ℤ)<1)
  have hv : V.card = s := scaled_size s hq
  have hm : M U = 0 := scaled_zero r (by decide : (0:ℤ)<1)
  have ht : M V = 0 := scaled_zero s hq
  have hlow (x : ℤ) (hx : x ∈ U) : 0 ≤ x ∧ x ≤ L := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    simpa only [one_mul] using label_bound r y hy
  have hhigh := scaled_dvd s q
  have hbig : 3*L < q := by unfold q; omega
  have h : Unique U V := separated_unique hlow hhigh hbig
  have hw := nonsymmetric h (nonsym_of_zero (by rw [hu]; exact hr) hm) (nonsym_of_zero (by rw [hv]; exact hs) ht)
  have hc : (plus U V).card = r*s := by rw [(size h).1,hu,hv]
  refine ⟨U,V,hu,hv,h,hw,homometric h,hc,?_⟩
  have he : (tripleEnergy (plus U V):ℝ) = (tripleEnergy U:ℝ) * tripleEnergy V := by
    exact_mod_cast energy_split hlow hhigh hbig
  rw [energy_real,energy_real,energy_real,hc,hu,hv,hm,ht,Nat.cast_zero,zero_add,zero_add,Nat.cast_mul] at he
  exact he

theorem attain_44 (s : ℕ) (hs : 3 ≤ s) :
    ∃ U V : Finset ℤ, Unique U V ∧ ¬ Congruent (plus U V) (minus U V) ∧
      C (plus U V) = C (minus U V) ∧ (plus U V).card = 3*s ∧
      (M (plus U V):ℝ) = 396*(s:ℝ)^3 - 756*(s:ℝ)^2 + 360*(s:ℝ) := by
  obtain ⟨U,V,_,_,h,hw,hc,hn,he⟩ := exact_family 3 s le_rfl hs
  refine ⟨U,V,h,hw,hc,hn,?_⟩
  unfold diag3 at he
  push_cast at he
  linarith only [he]

theorem attain_30 (s : ℕ) (hs : 3 ≤ s) :
    ∃ U V : Finset ℤ, U.card = s ∧ V.card = s ∧ Unique U V ∧ ¬ Congruent (plus U V) (minus U V) ∧
      C (plus U V) = C (minus U V) ∧ (plus U V).card = s*s ∧
      (M (plus U V):ℝ) = 30*(s:ℝ)^6 - 108*(s:ℝ)^5 + 138*(s:ℝ)^4 - 72*(s:ℝ)^3 + 12*(s:ℝ)^2 := by
  obtain ⟨U,V,hu,hv,h,hw,hc,hn,he⟩ := exact_family s s hs hs
  refine ⟨U,V,hu,hv,h,hw,hc,hn,?_⟩
  unfold diag3 at he
  linarith only [he]

end PhaseRecovery.Direct
#print axioms PhaseRecovery.Direct.exact_family
#print axioms PhaseRecovery.Direct.attain_44
#print axioms PhaseRecovery.Direct.attain_30

