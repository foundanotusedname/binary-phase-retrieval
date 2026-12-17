import Pilot.PhaseRecovery.Box

open Finset
namespace PhaseRecovery.Box
open Clip

def Dissociated (D : Finset ℤ) : Prop :=
  ∀ c : ℤ → ℤ, (∀ j ∈ D, |c j| ≤ 1) → (∑ j ∈ D, c j*j) = 0 → ∀ j ∈ D, c j = 0

def MaximalIn (D S : Finset ℤ) : Prop :=
  D ⊆ S ∧ Dissociated D ∧ ∀ E : Finset ℤ, D ⊆ E → E ⊆ S → Dissociated E → E = D

theorem signed_span {D S : Finset ℤ} (hm : MaximalIn D S) {x : ℤ} (hx : x ∈ S) :
    ∃ c : ℤ → ℤ, (∀ j ∈ D, |c j| ≤ 1) ∧ x = ∑ j ∈ D, c j*j := by
  classical
  by_cases h : x ∈ D
  · refine ⟨fun j => if x=j then 1 else 0,fun j _ => by by_cases hx : x=j <;> simp [hx],?_⟩
    simp [ite_mul,h]
  have hb : ¬ Dissociated (insert x D) := by
    intro hd
    have he := hm.2.2 _ (subset_insert x D) (insert_subset hx hm.1) hd
    have hx' : x ∈ insert x D := mem_insert_self _ _
    rw [he] at hx'
    exact h hx'
  unfold Dissociated at hb
  push_neg at hb
  obtain ⟨c,hc,he,j,hj,hn⟩ := hb
  rw [sum_insert h] at he
  have hcd (i : ℤ) (hi : i ∈ D) := hc i (mem_insert_of_mem hi)
  have hcx : c x ≠ 0 := by
    intro hz
    have hsum : (∑ j ∈ D, c j*j) = 0 := by simpa [hz] using he
    rcases mem_insert.mp hj with rfl|hj
    · exact hn hz
    exact hn (hm.2.1 c hcd hsum j hj)
  have ht := abs_le.mp (hc x (mem_insert_self _ _))
  have hor : c x = -1 ∨ c x = 1 := by omega
  rcases hor with hl|hr
  · refine ⟨c,hcd,?_⟩
    rw [hl,neg_one_mul] at he
    omega
  · refine ⟨fun i => -c i,fun i hi => by simpa only [abs_neg] using hcd i hi,?_⟩
    rw [hr,one_mul] at he
    simp only [neg_mul,sum_neg_distrib]
    omega

theorem signed_differences {D W : Finset ℤ} {w₀ : ℤ}
    (hm : MaximalIn D (W.image (fun w => w-w₀))) (w : ℤ) (hw : w ∈ W) :
    ∃ d : D → ℤ, (∀ j, |d j| ≤ 1) ∧ w-w₀ = ∑ j : D, d j*j.val := by
  obtain ⟨c,hc,he⟩ := signed_span hm (mem_image_of_mem _ hw)
  refine ⟨fun j => c j.val, fun j => hc j.val j.property, ?_⟩
  exact he.trans (sum_attach D (fun j => c j * j)).symm

theorem rank_pos {X Y D : Finset ℤ} (hc : C X = C Y) {w₀ : ℤ} (hw : w₀ ∈ W X Y)
    (hd : MaximalIn D ((W X Y).image (fun w => w-w₀))) : 0 < D.card := by
  by_contra! ht
  have hempty : D = ∅ := card_eq_zero.mp (by omega)
  have hsub : W X Y ⊆ {w₀} := by
    intro w hw'
    obtain ⟨c,_,he⟩ := signed_span hd (mem_image_of_mem _ hw')
    rw [hempty,sum_empty,sub_eq_zero] at he
    exact mem_singleton.mpr he
  have hu := card_le_card hsub
  have hl := card_pos.mpr (show (W X Y).Nonempty from ⟨_,hw⟩)
  rw [card_singleton] at hu
  have hh := W_card X Y hc
  omega

theorem B8_dimension (X Y : Finset ℤ) (hc : C X = C Y) (hx : X.Nonempty)
    (w₀ : ℤ) (hw : w₀ ∈ W X Y) (hm : M X ≤ X.card^3)
    (hs : 32*(X.card + 2*X.card*(X \ Y).card + E X) ≤ X.card^2)
    (D : Finset ℤ) (hd : MaximalIn D ((W X Y).image (fun w => w-w₀))) :
    X.card^3 ≤ 56 * (D.card*262144)^D.card := by
  have hr : 0 < Fintype.card D := by simpa using rank_pos hc hw hd
  have h := volume_bound X Y hc hx w₀ hw hm hs (fun j : D => j.val) (fun _ => 1) hr
    (fun _ => Nat.one_pos) (by simpa only [Nat.cast_one] using signed_differences hd)
  simpa using h

end PhaseRecovery.Box
#print axioms PhaseRecovery.Box.B8_dimension
