import Pilot.PhaseRecovery.IntegerPool
import Pilot.PhaseRecovery.Dedup

open Finset
namespace PhaseRecovery.LinearPool
variable {G : Type*} [AddCommGroup G] [LinearOrder G]

def integerTrials (S : Finset G) (T : G → ℕ) (k B : ℕ) :=
  (S.image fun d => ({0,d} : Finset G)) ∪
    ((S ×ˢ S).biUnion fun p =>
      let V := candidatePool S p.1 p.2
      if T 0 ≤ V.card ∧ V.card ≤ T 0 + k then integerPool V T B else ∅)

def integerEnumerate (S : Finset G) (T : G → ℕ) (k B : ℕ) :=
  (integerTrials S T k B).filter fun Y => verify S T Y = true

theorem integerTrials_card (S : Finset G) (T : G → ℕ) (k B : ℕ) :
    (integerTrials S T k B).card ≤ S.card + S.card^2 * 2^B := by
  unfold integerTrials
  refine (card_union_le _ _).trans (Nat.add_le_add card_image_le ?_)
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _p ∈ S ×ˢ S, 2^B := by
      apply sum_le_sum
      intro p _
      dsimp only
      split
      · exact integerPool_card _ _ _
      · simp
    _ = _ := by rw [sum_const,smul_eq_mul,card_product,pow_two]

theorem integerEnumerate_sound (X Y : Finset G) (k B : ℕ) (hy : Y ∈ integerEnumerate (supp X) (C X) k B) :
    C X = C Y := (verify_iff X Y).mp (mem_filter.mp hy).2

theorem integerEnumerate_covers (X : Finset G) (hx : X.Nonempty) :
    ∃ a : G, X.image (fun x => a+x) ∈ integerEnumerate (supp X) (C X) (poolSlack X)
      (budget X.card (cap X.card (poolSlack X) (E X)) (E X)) := by
  have h0 : C X 0 = X.card := by unfold C; rw [filter_true_of_mem (fun y hy => by simpa using hy)]
  suffices ∃ a : G, X.image (fun x => a+x) ∈ integerTrials (supp X) (C X) (poolSlack X)
      (budget X.card (cap X.card (poolSlack X) (E X)) (E X)) by
    obtain ⟨a,ha⟩ := this
    exact ⟨a,mem_filter.mpr ⟨ha,(verify_iff _ _).mpr (C_shift X a).symm⟩⟩
  by_cases hn : X.card ≤ 2
  · obtain ⟨a,ha⟩ := hx
    have aux (b : G) (hb : b ∈ X) (he : X = {a,b}) :
        X.image (fun x => -a+x) ∈ ((supp X).image fun d => ({0,d} : Finset G)) := by
      refine mem_image.mpr ⟨b-a,pair_diff ha hb,?_⟩
      rw [he,image_insert,image_singleton,neg_add_cancel,show -a+b=b-a by abel]
    refine ⟨-a,mem_union_left _ ?_⟩
    rcases (X.erase a).eq_empty_or_nonempty with he|⟨b,hb⟩
    · apply aux a ha
      rw [insert_eq_of_mem (mem_singleton_self a)]
      simpa [he] using (insert_erase ha).symm
    · obtain ⟨hne,hb⟩ := mem_erase.mp hb
      apply aux b hb
      symm
      apply eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
      simpa [hne.symm] using hn
  obtain ⟨q,hq,r,hr,a,hs,hk⟩ := pool_witness X (by omega)
  refine ⟨a,mem_union_right _ (mem_biUnion.mpr ⟨(q,r),mem_product.mpr ⟨hq,hr⟩,?_⟩)⟩
  dsimp only
  let Y := X.image (fun x => a+x)
  have hcard : Y.card = X.card := card_image_of_injective _ (add_right_injective a)
  have hle : X.card ≤ (candidatePool (supp X) q r).card := hcard.symm.le.trans (card_le_card hs)
  rw [h0,if_pos ⟨hle,hk⟩]
  have hh := integerPool_complete Y _ hs (by omega) (poolSlack X) (by rw [hcard]; exact hk)
  rw [hcard,E_congr (C_shift X a),C_shift X a] at hh
  exact hh




/-- The same finite list works for every realization of a nonempty input table. -/
theorem integer_enumeration_16B (X : Finset G) (hx : X.Nonempty) :
    let Y := integerEnumerate (supp X) (C X) (poolSlack X) (freeBudget X)
    (∀ Z ∈ Y, C X = C Z) ∧
    (∀ Z : Finset G, C X = C Z → ∃ a : G, Z.image (fun z => a+z) ∈ Y) ∧
    Y.card ≤ (supp X).card + (supp X).card^2 * 2^freeBudget X := by
  refine ⟨fun Z hz => integerEnumerate_sound X Z _ _ hz,?_,(card_filter_le _ _).trans (integerTrials_card _ _ _ _)⟩
  intro Z hz
  have hs : supp Z = supp X := by
    ext d
    rw [diff_mem_iff,diff_mem_iff,hz]
  have hzero (W : Finset G) : C W 0 = W.card := by
    unfold C
    rw [filter_true_of_mem (fun y hy => by simpa using hy)]
  have hc : Z.card = X.card := by rw [← hzero,← hzero X,hz]
  have hne : Z.Nonempty := card_pos.mp (hc.symm ▸ card_pos.mpr hx : 0 < Z.card)
  have hh := integerEnumerate_covers Z hne
  unfold poolSlack at hh
  rw [hs,← hz,hc,← E_congr hz,← H_congr hz] at hh
  exact hh

end PhaseRecovery.LinearPool
#print axioms PhaseRecovery.LinearPool.integer_enumeration_16B
