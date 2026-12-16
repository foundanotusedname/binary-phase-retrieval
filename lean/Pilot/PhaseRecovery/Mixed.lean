import Pilot.PhaseRecovery.Anchors

open Finset
namespace PhaseRecovery
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def mixed (X Y : Finset G) (d : G) := (X.filter fun a => a+d ∈ Y).card

theorem mixed_edges (X Y : Finset G) (d : G) :
    ((X ×ˢ Y).filter fun p => p.2-p.1=d).card = mixed X Y d := by
  unfold mixed
  refine card_bij' (fun p _ => p.1) (fun a _ => (a,a+d)) ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ h
    simp only [mem_filter,mem_product] at h
    change a ∈ X.filter fun x => x+d ∈ Y
    rw [← h.2]
    exact mem_filter.mpr ⟨h.1.1,by simpa using h.1.2⟩
  · intro a h
    exact mem_filter.mpr ⟨mem_product.mpr (mem_filter.mp h),by simp⟩
  · rintro ⟨a,b⟩ h
    change (a,a+d) = (a,b)
    rw [← (mem_filter.mp h).2]
    simp
  · intros
    rfl

theorem mixed_mass (X Y : Finset G) (S : Finset G)
    (h : ∀ p ∈ X ×ˢ Y, p.2-p.1 ∈ S) : ∑ d ∈ S, mixed X Y d = X.card * Y.card := by
  let f (p : G × G) := p.2-p.1
  have he := sum_fiberwise_of_maps_to (g := f) h (fun _ => (1 : ℕ))
  simp only [f,← card_eq_sum_ones,mixed_edges,card_product] at he
  exact he

def repeatedMixed (X Y : Finset G) :=
  (X ×ˢ Y).filter fun p => 1 < mixed X Y (p.2-p.1)

theorem repeated_cost (X Y : Finset G) (S : Finset G)
    (h : ∀ p ∈ X ×ˢ Y, p.2-p.1 ∈ S) :
    (repeatedMixed X Y).card = ∑ d ∈ S, if 1 < mixed X Y d then mixed X Y d else 0 := by
  let f (p : G × G) := p.2-p.1
  unfold repeatedMixed
  rw [card_filter,← sum_fiberwise_of_maps_to (g := f) h]
  refine sum_congr rfl fun d _ => ?_
  calc
    _ = ∑ _p ∈ (X ×ˢ Y).filter (fun p => f p = d),
          if 1 < mixed X Y d then 1 else (0 : ℕ) := by
      refine sum_congr rfl fun p hp => ?_
      dsimp [f] at *
      rw [(mem_filter.mp hp).2]
    _ = _ := by rw [sum_const,Nat.nsmul_eq_mul]; simp only [f,mixed_edges]; split <;> simp

theorem mixed_split (X Y : Finset G) (d : G) :
    mixed X Y d ≤ C X d + mixed X (Y \ X) d := by
  let A := X.filter fun a => a+d ∈ X
  let B := X.filter fun a => a+d ∈ Y \ X
  apply le_trans _ (card_union_le A B)
  apply card_le_card
  intro a ha
  obtain ⟨hx,hy⟩ := mem_filter.mp ha
  by_cases h : a+d ∈ X
  · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hx,mem_sdiff.mpr ⟨hy,h⟩⟩)

theorem mixed_repeated_arithmetic {r c k : ℕ} (h : r ≤ c+k) :
    (if 1 < r then r else 0) ≤ c*(c-1)+2*k := by
  split
  · by_cases hc : c ≤ 1
    · omega
    · have := Nat.le_mul_of_pos_right c (show 0 < c-1 by omega)
      omega
  · exact Nat.zero_le _

/-- B8 (5), improved by counting only new second endpoints. -/
theorem mixed_repeated_bound (X Y : Finset G) :
    (repeatedMixed X Y).card ≤ X.card + E X + 2*X.card*(Y \ X).card := by
  let S := insert (0 : G) (supp X ∪ ((X ×ˢ Y).image fun p => p.2-p.1))
  have h : ∀ p ∈ X ×ˢ Y, p.2-p.1 ∈ S := fun p hp =>
    mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hp))
  have h' : ∀ p ∈ X ×ˢ (Y \ X), p.2-p.1 ∈ S := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact h p (mem_product.mpr ⟨ha,(mem_sdiff.mp hb).1⟩)
  let cost := fun d => C X d * (if d = 0 then 0 else C X d - 1)
  have he : ∑ d ∈ S, cost d = E X := by
    rw [E_table]
    symm
    refine sum_subset (fun d hd => mem_insert_of_mem (mem_union_left _ hd)) ?_
    intro d _ hd
    have hz : C X d = 0 := Nat.eq_zero_of_not_pos (fun hpos => hd (diff_mem_iff.mpr hpos))
    simp [cost,hz]
  have hz : (∑ d ∈ S, if d = 0 then X.card else 0) = X.card := by
    rw [sum_ite_eq', if_pos (mem_insert_self _ _)]
  rw [repeated_cost X Y S h, ← he, mul_assoc 2, ← mixed_mass X (Y \ X) S h',mul_sum]
  conv_rhs => lhs; lhs; rw [← hz]
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  have hb := mixed_split X Y d
  by_cases hd : d = 0
  · have hh : C X d ≤ X.card := card_filter_le _ _
    rw [if_pos hd]
    split <;> omega
  · simp only [cost,if_neg hd,zero_add]
    exact mixed_repeated_arithmetic hb

theorem B8_count (X Y : Finset G) (hc : C X = C Y) :
    (repeatedMixed X Y).card ≤ X.card + 3*X.card*(X \ Y).card + E X := by
  have h := mixed_repeated_bound X Y
  rw [card_sdiff_comm (same_size hc).symm] at h
  rw [mul_assoc 2] at h
  rw [mul_assoc 3]
  omega

end PhaseRecovery

