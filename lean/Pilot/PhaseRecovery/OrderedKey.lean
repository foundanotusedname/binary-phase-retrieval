import Pilot.PhaseRecovery.IntegerEnum
import Mathlib.Data.List.Lex

open Finset
namespace PhaseRecovery.LinearPool
variable {G : Type*} [AddCommGroup G] [LinearOrder G]

def codes (flag : Bool) (X : Finset G) := (normalized flag X).image fun S => S.sort (· ≤ ·)

def orderedKey (flag : Bool) (X : Finset G) : Finset G :=
  if h : (codes flag X).Nonempty then ((codes flag X).min' h).toFinset else ∅

theorem orderedKey_mem (flag : Bool) (X : Finset G) (hx : X.Nonempty) :
    related flag X (orderedKey flag X) := by
  have h : (codes flag X).Nonempty := by
    obtain ⟨a,ha⟩ := hx
    exact ⟨_,mem_image_of_mem _ (mem_union_left _ (mem_image_of_mem _ ha))⟩
  rw [orderedKey,dif_pos h]
  have he := Finset.min'_mem (codes flag X) h
  obtain ⟨Y,hy,hy'⟩ := mem_image.mp he
  rw [← hy']
  simpa using (normalized_iff.mp hy).1

theorem orderedKey_eq {flag : Bool} {X Y : Finset G} (h : related flag X Y) :
    orderedKey flag X = orderedKey flag Y := by
  unfold orderedKey codes
  simp only [normalized_eq h]

theorem ordered_classes
    (flag : Bool) (X : Finset G) (hx : X.Nonempty) :
    let L := integerEnumerate (supp X) (C X) (poolSlack X) (freeBudget X)
    let D := L.image (orderedKey flag)
    (∀ Z ∈ D, C X = C Z) ∧
      (∀ Z : Finset G, C X = C Z → ∃! Y, Y ∈ D ∧ related flag Z Y) ∧
      D.card ≤ (supp X).card + (supp X).card^2 * 2^freeBudget X := by
  intro L D
  obtain ⟨sound,complete,hcard⟩ := integer_enumeration_16B X hx
  have hrel (Y : Finset G) (hy : Y ∈ L) : related flag Y (orderedKey flag Y) := by
    apply orderedKey_mem
    rw [← card_pos,← same_size (sound Y hy)]
    exact card_pos.mpr hx
  refine ⟨?_,?_,card_image_le.trans hcard⟩
  · intro Z hz
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hz
    apply (sound Y hy).trans
    obtain ⟨a,he|⟨_,he⟩⟩ := hrel Y hy
    · rw [he,C_shift]
    · rw [he,C_reflect]
  · intro Z hz
    obtain ⟨a,ha⟩ := complete Z hz
    let Y := Z.image (fun z => a+z)
    have hzy : related flag Z Y := ⟨a,Or.inl rfl⟩
    refine ⟨orderedKey flag Y,⟨mem_image_of_mem _ ha,related_trans hzy (hrel Y ha)⟩,?_⟩
    rintro W ⟨hw,hr⟩
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hw
    exact orderedKey_eq (related_trans (hrel U hu) (related_trans (related_symm hr) hzy))

end PhaseRecovery.LinearPool
#print axioms PhaseRecovery.LinearPool.ordered_classes

