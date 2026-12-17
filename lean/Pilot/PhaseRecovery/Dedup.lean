import Pilot.PhaseRecovery.Enumerate

open Finset
namespace PhaseRecovery.LinearPool
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Set the Boolean flag to include central inversion when removing duplicates. -/
def related (flag : Bool) (X Y : Finset G) : Prop :=
  ∃ a : G, Y = X.image (fun x => a+x) ∨ (flag = true ∧ Y = X.image (fun x => a-x))

theorem related_refl (flag : Bool) (X : Finset G) : related flag X X := by
  exact ⟨0,Or.inl (by simp)⟩

theorem related_symm {flag : Bool} {X Y : Finset G} (h : related flag X Y) : related flag Y X := by
  obtain ⟨a,h|⟨hf,h⟩⟩ := h
  · exact ⟨-a,Or.inl (by rw [h,image_image]; simp [Function.comp_def])⟩
  · exact ⟨a,Or.inr ⟨hf,by rw [h,image_image]; simp [Function.comp_def]⟩⟩

theorem related_trans {flag : Bool} {X Y Z : Finset G} (h : related flag X Y)
    (g : related flag Y Z) : related flag X Z := by
  obtain ⟨a,h|⟨hf,h⟩⟩ := h <;> obtain ⟨b,g|⟨hg,g⟩⟩ := g <;> rw [g,h,image_image]
  · exact ⟨b+a,Or.inl (by congr 1; funext; simp only [Function.comp_apply]; abel)⟩
  · exact ⟨b-a,Or.inr ⟨hg,by congr 1; funext; simp only [Function.comp_apply]; abel⟩⟩
  · exact ⟨b+a,Or.inr ⟨hf,by congr 1; funext; simp only [Function.comp_apply]; abel⟩⟩
  · exact ⟨b-a,Or.inl (by congr 1; funext; simp only [Function.comp_apply]; abel)⟩

/-- Normalize each nonempty set by moving an element to zero. -/
def normalized (flag : Bool) (X : Finset G) : Finset (Finset G) :=
  (X.image fun a => X.image (fun x => -a+x)) ∪
    (if flag then X.image fun a => X.image (fun x => a-x) else ∅)

theorem normalized_iff {flag : Bool} {X Z : Finset G} :
    Z ∈ normalized flag X ↔ related flag X Z ∧ 0 ∈ Z := by
  rw [normalized,mem_union]
  constructor
  · rintro (h|h)
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact ⟨⟨-a,Or.inl rfl⟩,mem_image.mpr ⟨a,ha,neg_add_cancel _⟩⟩
    · split at h
      · rename_i hf
        obtain ⟨a,ha,rfl⟩ := mem_image.mp h
        exact ⟨⟨a,Or.inr ⟨hf,rfl⟩⟩,mem_image.mpr ⟨a,ha,sub_self _⟩⟩
      · simp at h
  · rintro ⟨⟨a,h|⟨hf,h⟩⟩,hz⟩ <;> rw [h] at hz ⊢
    · obtain ⟨b,hb,hb'⟩ := mem_image.mp hz
      have he : -b = a := by exact (eq_neg_of_add_eq_zero_left hb').symm
      exact Or.inl (mem_image.mpr ⟨b,hb,by rw [he]⟩)
    · obtain ⟨b,hb,hb'⟩ := mem_image.mp hz
      have he : a = b := sub_eq_zero.mp hb'
      subst b
      rw [if_pos hf]
      exact Or.inr (mem_image_of_mem _ hb)

theorem normalized_eq {flag : Bool} {X Y : Finset G} (h : related flag X Y) :
    normalized flag X = normalized flag Y := by
  ext Z
  rw [normalized_iff,normalized_iff]
  exact and_congr ⟨related_trans (related_symm h),related_trans h⟩ Iff.rfl

/-- Take the smallest key among all representatives containing zero. -/
noncomputable def pickKey {α : Type*} [LinearOrder α] (key : Finset G → α)
    (S : Finset (Finset G)) : Finset G :=
  if h : S.Nonempty then (Finset.exists_min_image S key h).choose else ∅

noncomputable def canonical {α : Type*} [LinearOrder α] (key : Finset G → α)
    (flag : Bool) (X : Finset G) : Finset G := pickKey key (normalized flag X)
theorem canonical_mem {α : Type*} [LinearOrder α] (key : Finset G → α)
    (flag : Bool) (X : Finset G) (hx : X.Nonempty) : related flag X (canonical key flag X) := by
  have h : (normalized flag X).Nonempty := by
    obtain ⟨a,ha⟩ := hx
    exact ⟨_,mem_union_left _ (mem_image_of_mem _ ha)⟩
  rw [canonical,pickKey,dif_pos h]
  exact (normalized_iff.mp (Finset.exists_min_image _ key h).choose_spec.1).1

theorem canonical_eq {α : Type*} [LinearOrder α] (key : Finset G → α)
    {flag : Bool} {X Y : Finset G} (h : related flag X Y) :
    canonical key flag X = canonical key flag Y := by
  unfold canonical
  rw [normalized_eq h]

theorem distinct_classes {α : Type*} [LinearOrder α] (key : Finset G → α)
    (flag : Bool) (X : Finset G) (hx : X.Nonempty) :
    let L := enumerate (supp X) (C X) (poolSlack X) (freeBudget X)
    let D := L.image (canonical key flag)
    (∀ Z ∈ D, C X = C Z) ∧
      (∀ Z : Finset G, C X = C Z → ∃! Y, Y ∈ D ∧ related flag Z Y) ∧
      D.card ≤ (supp X).card + (supp X).card^2 * 2^freeBudget X := by
  intro L D
  obtain ⟨sound,complete,hcard⟩ := enumeration_16B X hx
  have hrel (Y : Finset G) (hy : Y ∈ L) : related flag Y (canonical key flag Y) := by
    apply canonical_mem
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
    refine ⟨canonical key flag Y,⟨mem_image_of_mem _ ha,related_trans hzy (hrel Y ha)⟩,?_⟩
    rintro W ⟨hw,hr⟩
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hw
    exact canonical_eq key (related_trans (hrel U hu) (related_trans (related_symm hr) hzy))

end PhaseRecovery.LinearPool
#print axioms PhaseRecovery.LinearPool.distinct_classes

