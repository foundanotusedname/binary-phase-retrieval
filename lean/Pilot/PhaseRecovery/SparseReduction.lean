import Pilot.PhaseRecovery.ThresholdMax
import Pilot.PhaseRecovery.Horner

open Finset
namespace PhaseRecovery.Encoding
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]

/-- Push the actual sparse records. The table is never queried away from S. -/
def rekey (S : Finset G) (T : G → ℕ) (f : G →+ H) (y : H) : ℕ :=
  ∑ x ∈ S, (if f x = y then T x else 0)

theorem rekey_table {X : Finset G} (hX : 0 ∈ X) (T : G → ℕ)
    (hr : ∀ i ∈ supp X, T i = C X i) {f : G →+ H} (hf : Set.InjOn f (sums (supp X))) :
    rekey (supp X) T f = C (X.image f) := by
  funext y
  by_cases hy : y ∈ supp (X.image f)
  · rw [map_supp] at hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [map_table hf hX x hx,rekey,sum_eq_single_of_mem x hx]
    · simp [hr x hx]
    · intro z hz hne
      simp [show f z ≠ f x from fun he => hne (map_inj hf hz hx he)]
  · have hz : C (X.image f) y = 0 := by rw [diff_mem_iff] at hy; omega
    rw [hz,rekey]
    apply sum_eq_zero
    intro x hx
    have he : f x ≠ y := by
      intro e
      apply hy
      rw [map_supp]
      exact mem_image.mpr ⟨x,hx,e⟩
    simp [he]

/-- Correctness of a normalized-output procedure on a promise about n,E,M. -/
def Recovers (P : ℕ → ℕ → ℕ → Prop) (run : Finset G → (G → ℕ) → Finset G) : Prop :=
  ∀ X : Finset G, X.Nonempty → P X.card (E X) (M X) →
    0 ∈ run (supp X) (C X) ∧ C X = C (run (supp X) (C X))

def transfer (codeFor : Finset G → G →+ H) (run : Finset H → (H → ℕ) → Finset H)
    (S : Finset G) (T : G → ℕ) :=
  let f := codeFor S
  decode f S (run (S.image f) (rekey S T f))

theorem transfer_normalized (P : ℕ → ℕ → ℕ → Prop) (codeFor : Finset G → G →+ H)
    (hf : ∀ S, Set.InjOn (codeFor S) (sums S)) (run : Finset H → (H → ℕ) → Finset H)
    (h : Recovers P run) (X : Finset G) (hX : 0 ∈ X) (hp : P X.card (E X) (M X)) :
    let Y := transfer codeFor run (supp X) (C X)
    0 ∈ Y ∧ C X = C Y := by
  let f := codeFor (supp X)
  have hi : Set.InjOn f (sums (supp X)) := hf _
  have hsub := anchored_subset hX
  have hiX : Set.InjOn f ↑X := fun _ h₁ _ h₂ e => map_inj hi (hsub h₁) (hsub h₂) e
  have hp' : P (X.image f).card (E (X.image f)) (M (X.image f)) := by
    rw [card_image_of_injOn hiX,map_E hi hsub,map_M hi hsub]
    exact hp
  obtain ⟨hzero,heq⟩ := h (X.image f) (image_nonempty.mpr ⟨_,hX⟩) hp'
  have hd := decode_solution hi hX hzero heq
  have ht := rekey_table hX (C X) (fun _ _ => rfl) hi
  change 0 ∈ decode f (supp X) (run ((supp X).image f) (rekey (supp X) (C X) f)) ∧
    C X = C (decode f (supp X) (run ((supp X).image f) (rekey (supp X) (C X) f)))
  rw [ht,← map_supp X f]
  exact ⟨hd.1,hd.2.2.1⟩

theorem transfer_recovery (P : ℕ → ℕ → ℕ → Prop) (codeFor : Finset G → G →+ H)
    (hf : ∀ S, Set.InjOn (codeFor S) (sums S)) (run : Finset H → (H → ℕ) → Finset H)
    (h : Recovers P run) : Recovers P (transfer codeFor run) := by
  intro X hx hp
  obtain ⟨a,ha⟩ := hx
  let Y := X.image (fun x => -a+x)
  have hY : 0 ∈ Y := mem_image.mpr ⟨a,ha,neg_add_cancel _⟩
  have he : C Y = C X := C_shift X (-a)
  have hp' : P Y.card (E Y) (M Y) := by rw [same_size he,E_congr he,M_congr he]; exact hp
  have hh := transfer_normalized P codeFor hf run h Y hY hp'
  dsimp only at hh
  rw [same_supp he,he] at hh
  exact hh

theorem to_lattice (d : ℕ) (P : ℕ → ℕ → ℕ → Prop) (run : Finset ℤ → (ℤ → ℕ) → Finset ℤ)
    (h : Recovers P run) :
    Recovers P (transfer (fun S : Finset (Fin d → ℤ) => code (radius S)) run) :=
  transfer_recovery P _ (fun S => code_inj_sums (radius_pos S) (box_radius S)) run h

theorem to_line {d : ℕ} (i : Fin d) (P : ℕ → ℕ → ℕ → Prop)
    (run : Finset (Fin d → ℤ) → ((Fin d → ℤ) → ℕ) → Finset (Fin d → ℤ))
    (h : Recovers P run) : Recovers P (transfer (fun _ => axis i) run) :=
  transfer_recovery P _ (fun _ => (axis_injective i).injOn) run h

end PhaseRecovery.Encoding
#print axioms PhaseRecovery.Encoding.rekey_table
#print axioms PhaseRecovery.Encoding.transfer_recovery
#print axioms PhaseRecovery.Encoding.to_lattice
#print axioms PhaseRecovery.Encoding.to_line
