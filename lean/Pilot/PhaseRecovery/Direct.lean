import Pilot.PhaseRecovery.Alignment
import Pilot.PhaseRecovery.PairCollisions

open Finset
namespace PhaseRecovery.Direct
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def plus (U V : Finset G) := (U ×ˢ V).image fun p => p.1+p.2

def minus (U V : Finset G) := (U ×ˢ V).image fun p => p.1-p.2

def Unique (U V : Finset G) := Set.InjOn (fun p : G × G => p.1+p.2) ↑(U ×ˢ V)

omit [DecidableEq G] in
theorem sub_inj {U V : Finset G} (h : Unique U V) :
    Set.InjOn (fun p : G × G => p.1-p.2) ↑(U ×ˢ V) := by
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨hc,hd⟩ := mem_product.mp hcd
  change a-b=c-d at he
  have hh : (a,d) = (c,b) := @h (a,d) (mem_product.mpr ⟨ha,hd⟩) (c,b) (mem_product.mpr ⟨hc,hb⟩)
    (show a+d=c+b by rw [← sub_add_cancel a b,he]; abel)
  simp only [Prod.mk.injEq] at hh ⊢
  exact ⟨hh.1,hh.2.symm⟩

theorem size {U V : Finset G} (h : Unique U V) :
    (plus U V).card = U.card * V.card ∧ (minus U V).card = U.card * V.card := by
  rw [plus,minus,card_image_of_injOn h,card_image_of_injOn (sub_inj h),card_product]
  exact ⟨rfl,rfl⟩



private theorem transport {U V : Finset G} (h : Unique U V) (t : G) :
    C (plus U V) t ≤ C (minus U V) t ∧ C (minus U V) t ≤ C (plus U V) t := by
  let D := ((U ×ˢ V) ×ˢ (U ×ˢ V)).filter fun p => p.1.1+p.1.2+t=p.2.1+p.2.2
  have hp : D.card = C (plus U V) t := by
    apply card_bij fun p _ => p.1.1+p.1.2
    · intro p hp
      obtain ⟨hm,he⟩ := mem_filter.mp hp
      obtain ⟨hx,hy⟩ := mem_product.mp hm
      exact mem_filter.mpr ⟨mem_image_of_mem _ hx,mem_image.mpr ⟨_,hy,he.symm⟩⟩
    · intro p hp q hq he
      obtain ⟨hp',hp''⟩ := mem_filter.mp hp
      obtain ⟨hq',hq''⟩ := mem_filter.mp hq
      exact Prod.ext (h (mem_product.mp hp').1 (mem_product.mp hq').1 he)
        (h (mem_product.mp hp').2 (mem_product.mp hq').2 (hp''.symm.trans ((congrArg (·+t) he).trans hq'')))
    · intro x hx
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
      obtain ⟨a,ha,he⟩ := mem_image.mp h₁
      obtain ⟨b,hb,hb'⟩ := mem_image.mp h₂
      exact ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,(congrArg (·+t) he).trans hb'.symm⟩,he⟩
  have hm : D.card = C (minus U V) t := by
    apply card_bij fun p _ => p.1.1-p.2.2
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ht
      simp only [D,mem_filter,mem_product] at ht
      obtain ⟨⟨⟨ha,hb⟩,hc,hd⟩,he⟩ := ht
      exact mem_filter.mpr ⟨mem_image.mpr ⟨(a,d),mem_product.mpr ⟨ha,hd⟩,rfl⟩,
        mem_image.mpr ⟨(c,b),mem_product.mpr ⟨hc,hb⟩,show c-b=a-d+t by
          rw [show c=a+b+t-d by rw [he]; abel]; abel⟩⟩
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hp ⟨⟨u,v⟩,⟨s,r⟩⟩ hq he
      simp only [D,mem_filter,mem_product] at hp hq
      obtain ⟨⟨⟨ha,hb⟩,hc,hd⟩,he₁⟩ := hp
      obtain ⟨⟨⟨hu,hv⟩,hs,hr⟩,he₂⟩ := hq
      have hh : (a,d)=(u,r) := sub_inj h (mem_product.mpr ⟨ha,hd⟩) (mem_product.mpr ⟨hu,hr⟩) he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
      have hh' : (c,b)=(s,v) := sub_inj h (mem_product.mpr ⟨hc,hb⟩) (mem_product.mpr ⟨hs,hv⟩)
        (show c-b=s-v by rw [show c=a+b+t-d by rw [he₁]; abel,show s=a+v+t-d by rw [he₂]; abel]; abel)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh'
      rfl
    · intro x hx
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
      obtain ⟨⟨a,d⟩,h₃,he⟩ := mem_image.mp h₁
      obtain ⟨⟨c,b⟩,h₄,he'⟩ := mem_image.mp h₂
      obtain ⟨ha,hd⟩ := mem_product.mp h₃
      obtain ⟨hc,hb⟩ := mem_product.mp h₄
      change a-d=x at he
      change c-b=x+t at he'
      refine ⟨((a,b),(c,d)),mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha,hb⟩,
        mem_product.mpr ⟨hc,hd⟩⟩,?_⟩,he⟩
      change a+b+t=c+d
      rw [← sub_add_cancel a d,he,← sub_add_cancel c b,he']; abel
  rw [← hp,← hm]
  exact ⟨le_rfl,le_rfl⟩

theorem homometric {U V : Finset G} (h : Unique U V) : C (plus U V) = C (minus U V) := by
  funext d
  exact le_antisymm (transport h d).1 (transport h d).2


def Sym (A : Finset G) := ∃ t : G, ∀ x ∈ A, t-x ∈ A

theorem small_sym (A : Finset G) (h : A.card ≤ 2) : Sym A := by
  rcases A.eq_empty_or_nonempty with h0|⟨a,ha⟩
  · exact ⟨0,by simp [h0]⟩
  rcases (A.erase a).eq_empty_or_nonempty with he|⟨b,hb⟩
  · have he' : A = {a} := by simpa [he] using (insert_erase ha).symm
    exact ⟨a+a,by simp [he']⟩
  obtain ⟨hne,hb⟩ := mem_erase.mp hb
  have he : A = {a,b} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
    simpa [hne.symm] using h
  refine ⟨a+b,?_⟩
  rw [he]
  simp

theorem sym_left {U V : Finset G} (h : Sym U) : Congruent (plus U V) (minus U V) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a,Or.inr ?_⟩
  ext x
  rw [plus,minus,image_image]
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    exact mem_image.mpr ⟨(a-u,v),mem_product.mpr ⟨ha u hu,hv⟩,show a-(a-u-v)=u+v by abel⟩
  · intro h
    obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    exact mem_image.mpr ⟨(a-u,v),mem_product.mpr ⟨ha u hu,hv⟩,show a-u+v=a-(u-v) by abel⟩

theorem sym_right {U V : Finset G} (h : Sym V) : Congruent (plus U V) (minus U V) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a,Or.inl ?_⟩
  ext x
  rw [plus,minus,image_image]
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    exact mem_image.mpr ⟨(u,a-v),mem_product.mpr ⟨hu,ha v hv⟩,show a+(u-(a-v))=u+v by abel⟩
  · intro h
    obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    exact mem_image.mpr ⟨(u,a-v),mem_product.mpr ⟨hu,ha v hv⟩,show u+(a-v)=a+(u-v) by abel⟩

theorem sizes_ge_three {U V : Finset G} (h : ¬ Congruent (plus U V) (minus U V)) :
    3 ≤ U.card ∧ 3 ≤ V.card := by
  constructor
  · by_contra! hs
    exact h (sym_left (small_sym U (by omega)))
  · by_contra! hs
    exact h (sym_right (small_sym V (by omega)))

end PhaseRecovery.Direct
#print axioms PhaseRecovery.Direct.homometric
#print axioms PhaseRecovery.Direct.sizes_ge_three

