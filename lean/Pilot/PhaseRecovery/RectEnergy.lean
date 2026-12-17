import Pilot.PhaseRecovery.Rectangles

open Finset
namespace PhaseRecovery.Rectangle
variable {G : Type*} [DecidableEq G]

def proper (W : Finset G) (P : Finset (G × G)) :=
  (rects W P).filter (fun z => z.1.1 ≠ z.1.2 ∧ z.2.1 ≠ z.2.2)

theorem drop_degenerate (W : Finset G) (P : Finset (G × G)) :
    (rects W P).card ≤ (proper W P).card + 2*W.card^3 := by
  let A := W ×ˢ W ×ˢ W
  let R := A.image (fun p => ((p.1,p.1),p.2))
  let S := A.image (fun p => (p.2,(p.1,p.1)))
  have he : A.card = W.card^3 := by simp only [A,card_product]; ring
  have hsub : rects W P ⊆ proper W P ∪ (R ∪ S) := by
    rintro ⟨⟨u,v⟩,y,z⟩ hp
    have hw := (mem_filter.mp hp).1
    simp only [mem_product] at hw
    by_cases hu : u=v
    · subst v
      exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨(u,y,z),mem_product.mpr ⟨hw.1.1,mem_product.mpr hw.2⟩,rfl⟩))
    by_cases hy : y=z
    · subst z
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(y,u,v),mem_product.mpr ⟨hw.2.1,mem_product.mpr hw.1⟩,rfl⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨hp,hu,hy⟩)
  have hr : R.card ≤ W.card^3 := card_image_le.trans_eq he
  have hs : S.card ≤ W.card^3 := card_image_le.trans_eq he
  have hh := (card_le_card hsub).trans (card_union_le _ _)
  have hh' := card_union_le R S
  omega

variable [AddCommGroup G]

def tag (x : G) (p : G × G) := x+p.1-p.2

def encode (x : G) (q : (G × G) × (G × G)) :=
  ((tag x (q.1.1,q.2.1),tag x (q.1.2,q.2.2)),(tag x (q.1.1,q.2.2),tag x (q.1.2,q.2.1)))

theorem proper_le_E (W X : Finset G) (x : G) (P : Finset (G × G))
    (ht : ∀ p ∈ P, tag x p ∈ X) (hf : Set.InjOn (tag x) (P : Set (G × G))) :
    (proper W P).card ≤ E X := by
  rw [← pairCollisions_eq_E]
  apply card_le_card_of_injOn (encode x)
  · rintro ⟨⟨u,v⟩,y,z⟩ h
    obtain ⟨hr,h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨_,ha,hc,hb,he⟩ := mem_filter.mp hr
    change ((tag x (u,y),tag x (v,z)),(tag x (u,z),tag x (v,y))) ∈ pairCollisions X
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ht _ ha,ht _ he⟩,
      mem_product.mpr ⟨ht _ hb,ht _ hc⟩⟩,?_,?_⟩
    · simp only [tag]; abel
    · simp only [pairOrbit,mem_insert,mem_singleton,Prod.mk.injEq]
      rintro (⟨h,_⟩ | ⟨h,_⟩)
      · exact h₂ (congrArg Prod.snd (hf hb ha h)).symm
      · exact h₁ (congrArg Prod.fst (hf hb he h))
  · rintro ⟨⟨u,v⟩,y,z⟩ h ⟨⟨u',v'⟩,y',z'⟩ h' heq
    obtain ⟨_,ha,_,_,he⟩ := mem_filter.mp (mem_filter.mp h).1
    obtain ⟨_,ha',_,_,he'⟩ := mem_filter.mp (mem_filter.mp h').1
    simp only [encode,Prod.mk.injEq] at heq
    have h1 : (u,y) = (u',y') := hf ha ha' heq.1.1
    have h2 : (v,z) = (v',z') := hf he he' heq.1.2
    simp only [Prod.mk.injEq] at h1 h2 ⊢
    exact ⟨⟨h1.1,h2.1⟩,h1.2,h2.2⟩

def lost (W L : Finset G) (x : G) := L.filter fun y => y-x ∈ supp W

theorem row_loss (W L X : Finset G) (x : G) (hl : L ⊆ X) :
    (lost W L x).card^4 ≤ W.card^4 * (E X + 2*W.card^3) := by
  classical
  let B := lost W L x
  have he (y : G) : ∃ p : G × G, y ∈ B → p ∈ W ×ˢ W ∧ tag x p = y := by
    by_cases hy : y ∈ B
    · obtain ⟨⟨u,v⟩,hp,hq⟩ := mem_image.mp (mem_filter.mp hy).2
      change v-u = y-x at hq
      obtain ⟨hu,hv⟩ := mem_product.mp hp
      refine ⟨(v,u),fun _ => ⟨mem_product.mpr ⟨hv,hu⟩,?_⟩⟩
      change x+v-u=y
      rw [add_sub_assoc,hq]; abel
    · exact ⟨(x,x),fun h => (hy h).elim⟩
  choose f hf using he
  let P := B.image f
  have hp : P ⊆ W ×ˢ W := image_subset_iff.mpr fun y hy => (hf y hy).1
  have hi : Set.InjOn f (B:Set G) := by
    intro a ha b hb h
    exact (hf a ha).2.symm.trans ((congrArg (tag x) h).trans (hf b hb).2)
  have hc : P.card = B.card := card_image_of_injOn hi
  have ht (p : G × G) (h : p ∈ P) : tag x p ∈ X := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    rw [(hf y hy).2]
    exact hl (mem_filter.mp hy).1
  have hinj : Set.InjOn (tag x) (P : Set (G × G)) := by
    intro p h q h' heq
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h'
    rw [(hf y hy).2,(hf z hz).2] at heq
    exact congrArg f heq
  change B.card^4 ≤ _
  rw [← hc]
  exact (lower W P hp).trans (Nat.mul_le_mul_left _ ((drop_degenerate W P).trans
    (Nat.add_le_add_right (proper_le_E W X x P ht hinj) _)))

end PhaseRecovery.Rectangle
#print axioms PhaseRecovery.Rectangle.row_loss
