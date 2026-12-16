import Pilot.PhaseRecovery.Verify

open Finset
namespace PhaseRecovery
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def excessNeighbors (T : G → ℕ) (V : Finset G) (b : G) :=
  V.filter (fun a => T (a-b) < C V (a-b) ∧ a ≠ b)

def screen (T : G → ℕ) (V : Finset G) : Finset G :=
  V.filter fun b => (excessNeighbors T V b).card < T 0

theorem fake_neighbors (X V : Finset G) (hs : X ⊆ V) (b : G) (hb : b ∈ V) (hx : b ∉ X) :
    X ⊆ excessNeighbors (C X) V b := by
  intro a ha
  refine mem_filter.mpr ⟨hs ha,?_,fun he => hx (he ▸ ha)⟩
  apply card_lt_card
  constructor
  · intro y hy
    obtain ⟨hy₁,hy₂⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hs hy₁,hs hy₂⟩
  · intro h
    exact hx (mem_filter.mp (h (mem_filter.mpr ⟨hb,by simpa using hs ha⟩))).1

theorem true_neighbors (X V : Finset G) (b : G) :
    let Y := V \ X
    (excessNeighbors (C X) V b).card ≤ Y.card + Y.card^2 +
      ∑ y ∈ Y, (C X (y-b) + (sumStarts X (b+y)).card) := by
  intro Y
  let near (y : G) := (X.filter fun a => a+(y-b) ∈ X) ∪ sumStarts X (b+y)
  let far := (supp Y).image (fun d => b+d)
  have hsub : excessNeighbors (C X) V b ⊆ (Y ∪ far) ∪ Y.biUnion near := by
    intro a ha
    obtain ⟨hav,ht,_⟩ := mem_filter.mp ha
    by_cases hax : a ∈ X
    · let d := a-b
      let starts (S : Finset G) := S.filter fun z => z+d ∈ S
      have hne : (starts V \ starts X).Nonempty := sdiff_nonempty.mpr
        fun h => (not_le.mpr ht) (card_le_card h)
      obtain ⟨u,hu⟩ := hne
      obtain ⟨huv,hux⟩ := mem_sdiff.mp hu
      obtain ⟨hu₁,hu₂⟩ := mem_filter.mp huv
      by_cases h : u ∈ X
      · have hy : u+d ∈ Y := mem_sdiff.mpr ⟨hu₂,fun hh => hux (mem_filter.mpr ⟨h,hh⟩)⟩
        refine mem_union_right _ (mem_biUnion.mpr ⟨u+d,hy,mem_union_right _ ?_⟩)
        exact mem_filter.mpr ⟨hax, by rw [show b+(u+d)-a = u by dsimp [d]; abel]; exact h⟩
      · have hy : u ∈ Y := mem_sdiff.mpr ⟨hu₁,h⟩
        by_cases h' : u+d ∈ X
        · refine mem_union_right _ (mem_biUnion.mpr ⟨u,hy,mem_union_left _ ?_⟩)
          exact mem_filter.mpr ⟨hax,by rw [show a+(u-b)=u+d by dsimp [d]; abel]; exact h'⟩
        · have hd := pair_diff hy (show u+d ∈ Y from mem_sdiff.mpr ⟨hu₂,h'⟩)
          exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,hd,by dsimp [d]; abel⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hav,hax⟩))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (table_size Y)) _))
    (card_biUnion_le.trans (sum_le_sum fun _ _ => card_union_le _ _))))

theorem screen_eq (X V : Finset G) (hs : X ⊆ V)
    (hb : 4*(V \ X).card * E X < (X.card - ((V \ X).card^2 + 4*(V \ X).card))^2) :
    screen (C X) V = X := by
  have h0 : C X 0 = X.card := by
    unfold C
    rw [filter_true_of_mem (fun a ha => by simpa using ha)]
  ext b
  rw [screen,mem_filter,h0]
  constructor
  · rintro ⟨hv,ht⟩
    by_contra hx
    exact (not_le.mpr ht) (card_le_card (fake_neighbors X V hs b hv hx))
  · intro hx
    refine ⟨hs hx,?_⟩
    have h := true_neighbors X V b
    dsimp only at h
    have hcs := Distance.point_bound X (V \ X) b (fun h => (mem_sdiff.mp h).2 hx)
    by_contra! hbad
    apply (Nat.not_le_of_gt hb)
    exact le_trans (Nat.pow_le_pow_left (by omega) _) hcs

end PhaseRecovery

