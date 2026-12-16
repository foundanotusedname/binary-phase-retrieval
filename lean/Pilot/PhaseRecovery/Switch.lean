import Pilot.PhaseRecovery.Mixed
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Prod

open Finset
namespace PhaseRecovery.Switch
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]

theorem mixed_left_union (A B D : Finset G) (h : Disjoint A B) (d : G) :
    mixed (A ∪ B) D d = mixed A D d + mixed B D d := by
  unfold mixed
  rw [filter_union,card_union_of_disjoint]
  exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) h

theorem mixed_right_union (A B D : Finset G) (h : Disjoint A B) (d : G) :
    mixed D (A ∪ B) d = mixed D A d + mixed D B d := by
  unfold mixed
  have he : (D.filter fun x => x+d ∈ A ∪ B) =
      (D.filter fun x => x+d ∈ A) ∪ (D.filter fun x => x+d ∈ B) := by
    ext x
    simp only [mem_filter,mem_union,and_or_left]
  rw [he,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ ha hb => disjoint_left.mp h (mem_filter.mp ha).2 (mem_filter.mp hb).2

theorem mixed_neg (A B : Finset G) (d : G) : mixed A B d = mixed B A (-d) := by
  unfold mixed
  refine card_bij (fun a _ => a+d) ?_ ?_ ?_
  · intro a ha
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨h₂,by simpa using h₁⟩
  · intro a _ b _ he
    exact add_right_cancel he
  · intro b hb
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hb
    exact ⟨b + -d,mem_filter.mpr ⟨h₂,by simpa using h₁⟩,by simp⟩

theorem union_table (A B : Finset G) (h : Disjoint A B) (d : G) :
    C (A ∪ B) d = C A d + C B d + (mixed A B d + mixed A B (-d)) := by
  change mixed (A ∪ B) (A ∪ B) d = _
  rw [mixed_left_union _ _ _ h,mixed_right_union _ _ _ h,mixed_right_union _ _ _ h,
    mixed_neg B A d]
  unfold C mixed
  omega

def mass (D : Finset (G × H)) (v : G) := (D.filter fun x => x.1 = v).card

variable [Fintype H]

def fiber (b : G) : Finset (G × H) := {b} ×ˢ univ

def points (D : Finset (G × H)) (b : G) := D ∪ fiber b

theorem in_fiber {x : G × H} {b : G} : x ∈ fiber b ↔ x.1 = b := by simp only [fiber,mem_product,mem_singleton,mem_univ,and_true]

theorem in_points {D : Finset (G × H)} {x : G × H} {b : G} :
    x ∈ points D b ↔ x ∈ D ∨ x.1 = b := by rw [points,mem_union,in_fiber]

theorem off_fiber {D : Finset (G × H)} {b : G} (h : ∀ x ∈ D, x.1 ≠ b) :
    Disjoint D (fiber b) := disjoint_left.mpr fun x hx hf => h x hx (in_fiber.mp hf)

theorem card_points (D : Finset (G × H)) (b : G) (h : ∀ x ∈ D, x.1 ≠ b) :
    (points D b).card = D.card + Fintype.card H := by
  rw [points,card_union_of_disjoint (off_fiber h)]
  simp [fiber]

theorem fiber_cross (D : Finset (G × H)) (b : G) (d : G × H) :
    mixed D (fiber b) d = mass D (b-d.1) := by
  unfold mixed mass
  congr 1
  ext x
  simp only [mem_filter,in_fiber,Prod.fst_add,eq_sub_iff_add_eq]

theorem fiber_table (b : G) (d : G × H) :
    C (fiber b) d = if d.1 = 0 then Fintype.card H else 0 := by
  unfold C
  by_cases hd : d.1 = 0
  · rw [if_pos hd,filter_true_of_mem]
    · simp [fiber]
    · intro x hx
      rw [in_fiber,Prod.fst_add,in_fiber.mp hx,hd,add_zero]
  · rw [if_neg hd,card_eq_zero,filter_eq_empty_iff]
    intro x hx hy
    rw [in_fiber,Prod.fst_add,in_fiber.mp hx,add_eq_left] at hy
    exact hd hy

theorem switch_table (D : Finset (G × H)) (b : G)
    (h₁ : ∀ x ∈ D, x.1 ≠ b) (h₂ : ∀ x ∈ D, x.1 ≠ -b)
    (hs : ∀ t, mass D (-t) = mass D t) : C (points D b) = C (points D (-b)) := by
  funext d
  rw [points,points,union_table _ _ (off_fiber h₁),union_table _ _ (off_fiber h₂),
    fiber_table,fiber_table,fiber_cross,fiber_cross,fiber_cross,fiber_cross,Prod.fst_neg,
    show -b-d.1 = -(b - -d.1) by abel, show -b - -d.1 = -(b-d.1) by abel,hs,hs]
  omega

omit [Fintype H] [AddCommGroup H] [DecidableEq H] in
theorem mass_even (D : Finset (G × H)) (hi : Set.InjOn Prod.fst (D : Set (G × H)))
    (he : ∀ x ∈ D, ∃ y ∈ D, y.1 = -x.1) (t : G) : mass D (-t) = mass D t := by
  have hm (v : G) : mass D v = if ∃ x ∈ D, x.1 = v then 1 else 0 := by
    unfold mass
    split
    · rename_i h
      obtain ⟨x,hx,rfl⟩ := h
      have hh : (D.filter fun a => a.1 = x.1) = {x} := by
        ext a
        rw [mem_filter,mem_singleton]
        exact ⟨fun h => hi h.1 hx h.2, fun h => by subst a; exact ⟨hx,rfl⟩⟩
      rw [hh,card_singleton]
    · rename_i h
      rw [card_eq_zero,filter_eq_empty_iff]
      exact fun x hx hh => h ⟨x,hx,hh⟩
  have he' : (∃ x ∈ D, x.1 = -t) ↔ ∃ x ∈ D, x.1 = t := by
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨y,hy,e⟩ := he x hx
      exact ⟨y,hy,by rw [e,h,neg_neg]⟩
    · rintro ⟨x,hx,rfl⟩
      exact he x hx
  rw [hm,hm,if_congr he' rfl rfl]

theorem force_fiber {D : Finset (G × H)} (hi : Set.InjOn Prod.fst (D : Set (G × H)))
    {x y : G × H} {b : G} (hx : x ∈ points D b) (hy : y ∈ points D b)
    (he : x.1 = y.1) (hne : x ≠ y) : x.1 = b := by
  rcases in_points.mp hx with h|h
  · rcases in_points.mp hy with k|k
    · exact (hne (hi h k he)).elim
    · exact he.trans k
  · exact h

/-- Orient the test as Y = w ± X. The translation would send x₀ to the missing
first coordinate x₀ - 2b, whereas the reflection would impose two different sums. -/
theorem switch_inequivalent (D : Finset (G × H)) (b : G) (t : H) (ht : t ≠ 0)
    (hi : Set.InjOn Prod.fst (D : Set (G × H)))
    (hoff : ∀ x ∈ D, x.1 ≠ b)
    (x₀ x₁ y₀ y₁ : G × H) (hx₀ : x₀ ∈ D) (hx₁ : x₁ ∈ D) (hy₀ : y₀ ∈ D) (hy₁ : y₁ ∈ D)
    (he₀ : y₀.1 = -x₀.1) (he₁ : y₁.1 = -x₁.1)
    (hd : x₀.2 + y₀.2 ≠ x₁.2 + y₁.2)
    (hmiss : ∀ z ∈ D, z.1 ≠ x₀.1-b-b) : ¬ Congruent (points D (-b)) (points D b) := by
  have hf (v : H) : (b,v) ∈ points D b := in_points.mpr (.inr rfl)
  rintro ⟨w,h|h⟩
  · have hm (x : G × H) (hx : x ∈ points D b) : w+x ∈ points D (-b) := by
      rw [h]; exact mem_image_of_mem _ hx
    have hw : w.1+b = -b := force_fiber hi (hm _ (hf t)) (hm _ (hf 0)) rfl
      (fun e => ht (congrArg Prod.snd (add_left_cancel e)))
    have hw' : w.1 = -b-b := eq_sub_iff_add_eq.mpr hw
    rcases in_points.mp (hm x₀ (in_points.mpr (.inl hx₀))) with h₀|h₀
    · exact hmiss _ h₀ (by rw [Prod.fst_add,hw']; abel)
    · exact hoff _ hx₀ (add_left_cancel (h₀.trans hw.symm))
  · have hm (x : G × H) (hx : x ∈ points D b) : w-x ∈ points D (-b) := by
      rw [h]; exact mem_image_of_mem _ hx
    have hw : w.1-b = -b := force_fiber hi (hm _ (hf t)) (hm _ (hf 0)) rfl
      (fun e => ht (congrArg Prod.snd (sub_right_injective e)))
    have hw' : w.1 = 0 := by rw [sub_eq_iff_eq_add.mp hw,neg_add_cancel]
    have rel (x y : G × H) (hx : x ∈ D) (hy : y ∈ D) (he : y.1 = -x.1) :
        x.2+y.2 = w.2 := by
      have hh : (w-x).1 = y.1 := by rw [Prod.fst_sub,hw',zero_sub,he]
      rcases in_points.mp (hm x (in_points.mpr (.inl hx))) with h₀|h₀
      · have hh' : w-x = y := hi h₀ hy hh
        rw [← hh',Prod.snd_sub]; abel
      · rw [Prod.fst_sub,hw',zero_sub] at h₀
        exact (hoff x hx (neg_injective h₀)).elim
    exact hd ((rel _ _ hx₀ hy₀ he₀).trans (rel _ _ hx₁ hy₁ he₁).symm)

end PhaseRecovery.Switch

