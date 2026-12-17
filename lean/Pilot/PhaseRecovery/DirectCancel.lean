import Pilot.PhaseRecovery.Direct
import Mathlib.Data.Finset.Max

open Finset
namespace PhaseRecovery.Direct

private theorem cancel_min {U V W : Finset ℤ} (hu : U.Nonempty) (hv : Unique U V)
    (he : plus U V = plus U W) {x : ℤ} (hx : x ∈ V) (hw : x ∉ W)
    (hsmall : ∀ y ∈ W, y < x → y ∈ V) : False := by
  let a := U.min' hu
  have ha : a ∈ U := min'_mem U hu
  have hh : a+x ∈ plus U V := mem_image.mpr ⟨(a,x),mem_product.mpr ⟨ha,hx⟩,rfl⟩
  rw [he] at hh
  obtain ⟨⟨b,y⟩,hp,hb⟩ := mem_image.mp hh
  obtain ⟨hb',hy⟩ := mem_product.mp hp
  have hab : a ≤ b := min'_le U b hb'
  have hxy : x ≠ y := fun h => hw (h ▸ hy)
  change b+y=a+x at hb
  have hy' := hsmall y hy (by omega)
  have heq : (b,y) = (a,x) := @hv (b,y) (mem_product.mpr ⟨hb',hy'⟩) (a,x) (mem_product.mpr ⟨ha,hx⟩) hb
  exact hxy (Prod.mk.inj heq).2.symm

theorem cancel_left {U V W : Finset ℤ} (hu : U.Nonempty) (hv : Unique U V) (hw : Unique U W)
    (he : plus U V = plus U W) : V = W := by
  by_contra hne
  let D := (V \ W) ∪ (W \ V)
  have hd : D.Nonempty := by
    by_contra h
    apply hne
    ext x
    constructor
    · intro hx
      by_contra e
      exact h ⟨x,mem_union_left _ (mem_sdiff.mpr ⟨hx,e⟩)⟩
    · intro hx
      by_contra e
      exact h ⟨x,mem_union_right _ (mem_sdiff.mpr ⟨hx,e⟩)⟩
  let x := D.min' hd
  have hx : x ∈ D := min'_mem D hd
  have hm (y : ℤ) (hy : y < x) : y ∉ D := fun hh => (not_le.mpr hy) (min'_le D y hh)
  rcases mem_union.mp hx with h|h
  · obtain ⟨hxv,hxw⟩ := mem_sdiff.mp h
    apply cancel_min hu hv he hxv hxw
    intro y hy hlt
    by_contra e
    exact hm y hlt (mem_union_right _ (mem_sdiff.mpr ⟨hy,e⟩))
  · obtain ⟨hxw,hxv⟩ := mem_sdiff.mp h
    apply cancel_min hu hw he.symm hxw hxv
    intro y hy hlt
    by_contra e
    exact hm y hlt (mem_union_left _ (mem_sdiff.mpr ⟨hy,e⟩))

theorem swap_unique {U V : Finset ℤ} (h : Unique U V) : Unique V U := by
  rintro ⟨b,a⟩ hp ⟨d,c⟩ hq he
  obtain ⟨hb,ha⟩ := mem_product.mp hp
  obtain ⟨hd,hc⟩ := mem_product.mp hq
  change b+a=d+c at he
  have eq : (a,b)=(c,d) := @h (a,b) (mem_product.mpr ⟨ha,hb⟩) (c,d) (mem_product.mpr ⟨hc,hd⟩)
    (show a+b=c+d by omega)
  exact Prod.ext (Prod.mk.inj eq).2 (Prod.mk.inj eq).1

theorem reflect_unique {U V : Finset ℤ} (h : Unique U V) (t : ℤ) :
    Unique U (V.image fun x => t-x) := by
  rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  obtain ⟨hc,hd⟩ := mem_product.mp hq
  change b ∈ V.image (fun x => t-x) at hb
  change d ∈ V.image (fun x => t-x) at hd
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
  change a+(t-u)=c+(t-v) at he
  have eq : (a,u)=(c,v) := sub_inj h (show (a,u) ∈ U ×ˢ V from mem_product.mpr ⟨ha,hu⟩)
    (show (c,v) ∈ U ×ˢ V from mem_product.mpr ⟨hc,hv⟩) (show a-u=c-v by omega)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  rfl

theorem swap_plus (U V : Finset ℤ) : plus U V = plus V U := by
  ext z
  simp only [plus,mem_image,Prod.exists,mem_product]
  constructor <;> rintro ⟨x,y,⟨hx,hy⟩,he⟩ <;> exact ⟨y,x,⟨hy,hx⟩,by omega⟩

theorem nonsymmetric {U V : Finset ℤ} (h : Unique U V) (hu : ¬ Sym U) (hv : ¬ Sym V) :
    ¬ Congruent (plus U V) (minus U V) := by
  have nonempty {W : Finset ℤ} (hw : ¬ Sym W) : W.Nonempty := by
    by_contra e
    exact hw ⟨0,fun x hx => (e ⟨x,hx⟩).elim⟩
  have sym {W : Finset ℤ} (a : ℤ) (he : W = W.image fun x => a-x) : Sym W := by
    refine ⟨a,fun x hx => ?_⟩
    exact he.symm ▸ (mem_image_of_mem (fun x => a-x) hx)
  rintro ⟨a,he|he⟩
  · apply hv
    apply sym a
    apply cancel_left (nonempty hu) h (reflect_unique h a)
    rw [he]
    ext z
    simp only [minus,plus,mem_image,Prod.exists,mem_product]
    constructor
    · rintro ⟨x,⟨u,v,⟨hu,hv⟩,rfl⟩,rfl⟩
      exact ⟨u,a-v,⟨hu,v,hv,rfl⟩,by omega⟩
    · rintro ⟨u,w,⟨hu,v,hv,rfl⟩,rfl⟩
      exact ⟨u-v,⟨u,v,⟨hu,hv⟩,rfl⟩,by omega⟩
  · apply hu
    apply sym a
    apply cancel_left (nonempty hv) (swap_unique h) (reflect_unique (swap_unique h) a)
    rw [swap_plus V U,he]
    ext z
    simp only [minus,plus,mem_image,Prod.exists,mem_product]
    constructor
    · rintro ⟨x,⟨u,v,⟨hu,hv⟩,rfl⟩,rfl⟩
      exact ⟨v,a-u,⟨hv,u,hu,rfl⟩,by omega⟩
    · rintro ⟨v,w,⟨hv,u,hu,rfl⟩,rfl⟩
      exact ⟨u-v,⟨u,v,⟨hu,hv⟩,rfl⟩,by omega⟩

end PhaseRecovery.Direct
#print axioms PhaseRecovery.Direct.nonsymmetric

