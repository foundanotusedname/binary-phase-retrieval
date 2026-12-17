import Pilot.PhaseRecovery.DirectEnergy

open Finset
namespace PhaseRecovery.Direct

private theorem difference_unique {a b c d q : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a < q) (hb' : b < q) (hc : q ∣ c) (hd : q ∣ d) (he : a+c=b+d) :
    a=b ∧ c=d := by
  obtain ⟨k,hk⟩ := dvd_sub hc hd
  rcases lt_trichotomy k 0 with h|h|h
  · have h₁ : k ≤ -1 := by omega
    nlinarith
  · rw [h,mul_zero] at hk
    omega
  · nlinarith [show 1 ≤ k by omega]

theorem separated_unique {U V : Finset ℤ} {L q : ℤ} (hl : ∀ x ∈ U, 0 ≤ x ∧ x ≤ L)
    (hv : ∀ y ∈ V, q ∣ y) (hq : 3*L < q) : Unique U V := by
  rintro ⟨a,c⟩ hp ⟨b,d⟩ hr he
  obtain ⟨ha,hc⟩ := mem_product.mp hp
  obtain ⟨hb,hd⟩ := mem_product.mp hr
  obtain ⟨h₁,h₂⟩ := hl a ha
  obtain ⟨h₃,h₄⟩ := hl b hb
  exact Prod.ext (difference_unique h₁ h₃ (by omega : a < q) (by omega) (hv c hc) (hv d hd) he).1
    (difference_unique h₁ h₃ (by omega : a < q) (by omega) (hv c hc) (hv d hd) he).2

private theorem decompose {U V : Finset ℤ} {x : Tri ℤ} (hx : x ∈ triples (plus U V)) :
    ∃ a ∈ triples U, ∃ b ∈ triples V, joint a b = x := by
  rcases x with ⟨x,y,z⟩
  simp only [triples,plus,mem_product,mem_image,Prod.exists] at hx
  obtain ⟨⟨a,b,⟨ha,hb⟩,rfl⟩,⟨c,d,⟨hc,hd⟩,rfl⟩,e,f,⟨he,hf⟩,rfl⟩ := hx
  exact ⟨(a,c,e),mem_product.mpr ⟨ha,mem_product.mpr ⟨hc,he⟩⟩,
    (b,d,f),mem_product.mpr ⟨hb,mem_product.mpr ⟨hd,hf⟩⟩,rfl⟩

theorem energy_split {U V : Finset ℤ} {L q : ℤ} (hl : ∀ x ∈ U, 0 ≤ x ∧ x ≤ L)
    (hv : ∀ y ∈ V, q ∣ y) (hq : 3*L < q) :
    tripleEnergy (plus U V) = tripleEnergy U * tripleEnergy V := by
  refine le_antisymm ?_ (energy_product (separated_unique hl hv hq))
  change (equalSums (plus U V)).card ≤ (equalSums U).card * (equalSums V).card
  rw [← card_product]
  let f := fun p : (Tri ℤ × Tri ℤ) × Tri ℤ × Tri ℤ => (joint p.1.1 p.2.1,joint p.1.2 p.2.2)
  have low (a : Tri ℤ) (ha : a ∈ triples U) : 0 ≤ ts a ∧ ts a < q := by
    simp only [triples,mem_product] at ha
    have h₁ := hl _ ha.1
    have h₂ := hl _ ha.2.1
    have h₃ := hl _ ha.2.2
    unfold ts
    omega
  have high (b : Tri ℤ) (hb : b ∈ triples V) : q ∣ ts b := by
    simp only [triples,mem_product] at hb
    exact dvd_add (dvd_add (hv _ hb.1) (hv _ hb.2.1)) (hv _ hb.2.2)
  refine (card_le_card (show equalSums (plus U V) ⊆ ((equalSums U) ×ˢ (equalSums V)).image f from ?_)).trans card_image_le
  rintro ⟨x,y⟩ hxy
  obtain ⟨hp,he⟩ := mem_filter.mp hxy
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  change x ∈ triples (plus U V) at hx
  change y ∈ triples (plus U V) at hy
  obtain ⟨a,ha,b,hb,rfl⟩ := decompose hx
  obtain ⟨c,hc,d,hd,rfl⟩ := decompose hy
  change ts (joint a b) = ts (joint c d) at he
  rw [joint_sum,joint_sum] at he
  obtain ⟨hu,hw⟩ := difference_unique (low a ha).1 (low c hc).1 (low a ha).2 (low c hc).2
    (high b hb) (high d hd) he
  exact mem_image.mpr ⟨((a,c),(b,d)),mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hc⟩,hu⟩,mem_filter.mpr ⟨mem_product.mpr ⟨hb,hd⟩,hw⟩⟩,rfl⟩

end PhaseRecovery.Direct
#print axioms PhaseRecovery.Direct.energy_split
