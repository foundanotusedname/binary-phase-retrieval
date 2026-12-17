import Pilot.PhaseRecovery.Switch
import Pilot.PhaseRecovery.PairCollisions

open Finset
namespace PhaseRecovery.LinearPool
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def forced (V : Finset G) (T : G → ℕ) : Finset G :=
  V.filter fun x => ∃ d ∈ supp V, d ≠ 0 ∧ C V d = T d ∧ x+d ∈ V

def column (L : Finset G) (x d : G) : ℕ :=
  (if x+d ∈ L then 1 else 0) + (if x-d ∈ L then 1 else 0)

theorem mono (X V : Finset G) (hx : X ⊆ V) (d : G) : C X d ≤ C V d := by
  apply card_le_card
  exact fun x h => mem_filter.mpr ⟨hx (mem_filter.mp h).1,hx (mem_filter.mp h).2⟩

theorem forced_sub (X V : Finset G) (hx : X ⊆ V) : forced V (C X) ⊆ X := by
  intro x h
  obtain ⟨hv,d,_,_,he,hd⟩ := mem_filter.mp h
  have hsub : X.filter (fun x => x+d ∈ X) ⊆ V.filter (fun x => x+d ∈ V) := by
    exact fun x h => mem_filter.mpr ⟨hx (mem_filter.mp h).1,hx (mem_filter.mp h).2⟩
  have heq := eq_of_subset_of_card_le hsub he.le
  have hm : x ∈ V.filter (fun x => x+d ∈ V) := mem_filter.mpr ⟨hv,hd⟩
  rw [← heq] at hm
  exact (mem_filter.mp hm).1

theorem no_unknown (B I : Finset G) (h : B ⊆ I) (d : G) (hd : d ∉ supp I) : C B d = 0 := by
  by_contra he
  exact hd (diff_mem_iff.mpr ((Nat.pos_of_ne_zero he).trans_le (mono B I h d)))

theorem linear (X V L : Finset G) (hx : X ⊆ V) (hl : L ⊆ X) (d : G) (hd : d ∉ supp (V \ L)) :
    C X d = C L d + ∑ x ∈ V \ L, column L x d * (if x ∈ X then 1 else 0) := by
  have hsub : X \ L ⊆ V \ L := fun x h => mem_sdiff.mpr ⟨hx (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  have hdis : Disjoint (X \ L) L := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'
  have eq := Switch.union_table _ _ hdis d
  have hcov : X \ L ∪ L = X := by
    ext x
    simp only [mem_union,mem_sdiff]
    by_cases h : x ∈ L
    · simp [h,hl h]
    · simp [h]
  rw [hcov,no_unknown _ _ hsub d hd,zero_add] at eq
  rw [eq]
  have hf : (V \ L).filter (fun x => x ∈ X) = X \ L := by
    ext x
    simp only [mem_filter,mem_sdiff]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hx h.1,h.2⟩,h.1⟩⟩
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,hf]
  simp only [column,sum_add_distrib,mixed,sub_eq_add_neg,card_filter]

theorem forced_linear (X V : Finset G) (hx : X ⊆ V) (d : G) (hd : d ∉ supp (V \ forced V (C X))) :
    C X d - C (forced V (C X)) d =
      ∑ x ∈ V \ forced V (C X), column (forced V (C X)) x d * (if x ∈ X then 1 else 0) := by
  have he := linear X V _ hx (forced_sub X V hx) d hd
  omega

end PhaseRecovery.LinearPool
#print axioms PhaseRecovery.LinearPool.forced_linear
