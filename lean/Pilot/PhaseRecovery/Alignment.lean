import Pilot.PhaseRecovery.Anchors
import Mathlib.Data.Nat.Find

open Finset
namespace PhaseRecovery
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Orbit of a finite set under translations and central reflection. -/
def Rep (Z Y : Finset G) := Congruent Y Z

theorem C_shift (X : Finset G) (w : G) : C (X.image (fun x => w+x)) = C X := by
  funext d
  unfold C
  symm
  apply card_bij (fun x _ => w+x)
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_image_of_mem _ ha,by rw [add_assoc]; exact mem_image_of_mem _ hb⟩
  · intro x _ y _ h
    exact add_left_cancel h
  · intro y hy
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h₁
    obtain ⟨z,hz,h⟩ := mem_image.mp h₂
    rw [add_assoc] at h
    exact ⟨x,mem_filter.mpr ⟨hx,by rw [← add_left_cancel h]; exact hz⟩,rfl⟩

theorem C_reflect (X : Finset G) (w : G) : C (X.image (fun x => w-x)) = C X := by
  funext d
  unfold C
  symm
  apply card_bij (fun x _ => w-(x+d))
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_image_of_mem _ hb,
      mem_image.mpr ⟨x,ha,by abel⟩⟩
  · intro x _ y _ h
    exact add_right_cancel (sub_right_injective h)
  · intro y hy
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h₁
    obtain ⟨z,hz,h⟩ := mem_image.mp h₂
    have hz' : z + d = x := by
      refine sub_right_injective (show w - (z + d) = w - x from ?_)
      calc
        w - (z+d) = (w-z)-d := by abel
        _ = w-x := by rw [h]; abel
    exact ⟨z,mem_filter.mpr ⟨hz,hz' ▸ hx⟩,by rw [hz']⟩

theorem rep_C {Z Y : Finset G} (h : Rep Z Y) : C Y = C Z := by
  obtain ⟨w,h | h⟩ := h
  · rw [h,C_shift]
  · rw [h,C_reflect]

/-- A third point missed by both orientations is encoded in a ghost of Z. -/
theorem third_or_ghost {X Z : Finset G} (h : C X = C Z) {a b c u v : G}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hu : u ∈ Z) (hv : v ∈ Z)
    (hd : b-a = v-u) :
    (∃ Y, Rep Z Y ∧ a ∈ Y ∧ b ∈ Y ∧ c ∈ Y) ∨ c-a+u ∈ ghost Z u v := by
  have hv' : b = a-u+v := by
    calc
      b = a+(b-a) := by abel
      _ = a-u+v := by rw [hd]; abel
  by_cases hx : c-a+u ∈ Z
  · exact .inl ⟨_, ⟨a-u, .inl rfl⟩,mem_image.mpr ⟨u,hu,by abel⟩,
      mem_image.mpr ⟨v,hv,hv'.symm⟩,mem_image.mpr ⟨_,hx,by abel⟩⟩
  by_cases hy : u+v-(c-a+u) ∈ Z
  · exact .inl ⟨_, ⟨a+v,.inr rfl⟩,mem_image.mpr ⟨v,hv,by abel⟩,
      mem_image.mpr ⟨u,hu,by rw [hv']; abel⟩,mem_image.mpr ⟨_,hy,by abel⟩⟩
  right
  refine mem_filter.mpr ⟨pool_iff.mpr ?_,hx,hy⟩
  rw [← same_supp h, show c-a+u-u = c-a by abel,
    show c-a+u-v = c-b by rw [hv']; abel]
  exact ⟨pair_diff ha hc,pair_diff hb hc⟩

theorem covered_excess {X Y : Finset G} (h : C X = C Y) {a b c : G}
    (ha : a ∈ Y) (hb : b ∈ Y) (hc : c ∈ Y) (ha' : a ∈ X) (hb' : b ∈ X) (hc' : c ∈ X) :
    (X \ Y).card ≤ excess X a b c := by
  have he : thirdPool X a b c = thirdPool Y a b c := by
    unfold thirdPool pool
    rw [same_supp h]
  rw [excess,← card_sdiff (pool_contains ha' hb' hc'),card_sdiff_comm (same_size h)]
  apply card_le_card
  intro z hz
  obtain ⟨hy,hx⟩ := mem_sdiff.mp hz
  exact mem_sdiff.mpr ⟨he.symm ▸ pool_contains ha hb hc hy,hx⟩

theorem row_bound {X Z : Finset G} (h : C X = C Z) (t : ℕ)
    (ht : ∀ Y, Rep Z Y → t ≤ (X \ Y).card) {a b u v : G}
    (ha : a ∈ X) (hb : b ∈ X) (hne : a ≠ b) (hu : u ∈ Z) (hv : v ∈ Z)
    (hd : b-a = v-u) :
    (X.card-2)*t ≤ (∑ c ∈ X, onDistinct (excess X) a b c) + (ghost Z u v).card * t := by
  let p (c : G) := c-a+u ∈ ghost Z u v
  have bad : (X.filter p).card ≤ (ghost Z u v).card := by
    apply card_le_card_of_injOn (fun c => c-a+u)
    · exact fun c hc => (mem_filter.mp hc).2
    · exact fun _ _ _ _ he => sub_left_injective (add_right_cancel he)
  have hbnd : (∑ c ∈ X, if p c then t else 0) ≤ (ghost Z u v).card * t := by
    rw [← sum_filter,sum_const,Nat.nsmul_eq_mul]
    exact Nat.mul_le_mul_right t bad
  have he := row_constant X ha hb (fun _ _ => t)
  simp only [edgeCost, if_neg hne] at he
  rw [← he]
  refine le_trans ?_ (Nat.add_le_add_left hbnd _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun c hc => ?_
  by_cases hs : a ≠ b ∧ a ≠ c ∧ b ≠ c
  · simp only [onDistinct,if_pos hs]
    rcases third_or_ghost h ha hb hc hu hv hd with ⟨Y,hY,hy₁,hy₂,hy₃⟩ | hbad
    · exact le_trans ((ht Y hY).trans
        (covered_excess (h.trans (rep_C hY).symm) hy₁ hy₂ hy₃ ha hb hc)) (Nat.le_add_right _ _)
    · rw [if_pos (show p c from hbad)]
      exact Nat.le_add_left _ _
  · simp [onDistinct,hs]

theorem alignment_raw (X Z : Finset G) (h : C X = C Z) (t : ℕ)
    (ht : ∀ Y, Rep Z Y → t ≤ (X \ Y).card) :
    X.card*(X.card-1)*((X.card-2)*t) ≤
      (X.card-2)*(2 * totalGhost X + E X) + totalGhost Z*t := by
  let f := fun a b => ∑ c ∈ X, onDistinct (excess X) a b c
  let g := fun u v => (ghost Z u v).card * t
  have he : sumEdges Z g = totalGhost Z*t := by
    unfold sumEdges totalGhost
    simp only [sumEdges,sum_mul,edgeCost,g,ite_mul,zero_mul]
  have hh := compare_edges X Z f g ((X.card-2)*t) h
    (fun _ ha _ hb hn _ hu _ hv hd => row_bound h t ht ha hb hn hu hv hd)
  rw [he] at hh
  unfold f at hh
  rw [sumDistinct_rows] at hh
  exact hh.trans (Nat.add_le_add_right (excess_sum X) _)

theorem minimum_rep (X Z : Finset G) :
    ∃ Y, Rep Z Y ∧ ∀ A, Rep Z A → (X \ Y).card ≤ (X \ A).card := by
  classical
  let p := fun k : ℕ => ∃ A, Rep Z A ∧ (X \ A).card = k
  have hp : ∃ k, p k := ⟨_,_,⟨0,.inl rfl⟩,rfl⟩
  obtain ⟨Y,hY,he⟩ := Nat.find_spec hp
  exact ⟨Y,hY,fun A hA => by rw [he]; exact Nat.find_min' hp ⟨A,hA,rfl⟩⟩


theorem excess_sum_M (X : Finset G) :
    sumDistinct X (excess X) ≤ (X.card - 2) * (2 * M X + E X) :=
  (excess_sum X).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (ghost_bound X)) _))

theorem alignment_two (X Z : Finset G) (h : C X = C Z) (t : ℕ)
    (ht : ∀ Y, Rep Z Y → t ≤ (X \ Y).card) :
    X.card*(X.card-1)*((X.card-2)*t) ≤
      (X.card-2)*(2 * M X + E X) + M Z*t :=
  (alignment_raw X Z h t ht).trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (ghost_bound X)) _))
    (Nat.mul_le_mul_right _ (ghost_bound Z)))

end PhaseRecovery

