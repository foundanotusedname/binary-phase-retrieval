import Pilot.PhaseRecovery.InputTable

open Finset Filter Real
namespace PhaseRecovery.LinearPool
variable {G : Type*} [AddCommGroup G] [LinearOrder G]

theorem normalized_card (flag : Bool) (X : Finset G) :
    (normalized flag X).card ≤ 2*X.card := by
  unfold normalized
  rw [two_mul]
  refine (card_union_le _ _).trans (Nat.add_le_add card_image_le ?_)
  split
  · exact card_image_le
  · simp

theorem normalized_member_card (flag : Bool) (X Y : Finset G)
    (hy : Y ∈ normalized flag X) : Y.card = X.card := by
  obtain ⟨a,h | ⟨_,h⟩⟩ := (normalized_iff.mp hy).1
  · rw [h,card_image_of_injective _ (add_right_injective a)]
  · rw [h,card_image_of_injective _ (by intro x y he; exact sub_right_injective he)]

theorem codes_card (flag : Bool) (X : Finset G) : (codes flag X).card ≤ 2*X.card :=
  card_image_le.trans (normalized_card flag X)

theorem code_length (flag : Bool) (X : Finset G) (ds : List G) (hd : ds ∈ codes flag X) :
    ds.length = X.card := by
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hd
  rw [Finset.length_sort,normalized_member_card _ _ _ hy]

/-- Enumerate both signs before taking the minimum. Charge at most n comparisons
per insertion in an n-key list and the full list length for each lexicographic
comparison. Equality of two final representatives uses the same sorted keys. -/
def keyWork (flag : Bool) (X : Finset G) :=
  2*X.card*(X.card+1) +
  (∑ Y ∈ normalized flag X, Y.card*(Y.card+1)) +
  (∑ ds ∈ codes flag X, (ds.length+1))

def keyCap (n : ℕ) := 2*n*(n+1) + (2*n)*(n*(n+1)) + 2*n*(n+1)

theorem keyWork_le (flag : Bool) (X : Finset G) : keyWork flag X ≤ keyCap X.card := by
  have hf : (∑ Y ∈ normalized flag X, Y.card*(Y.card+1)) ≤ 2*X.card*(X.card*(X.card+1)) := by
    calc
      _ = ∑ _Y ∈ normalized flag X, X.card*(X.card+1) := by
        apply sum_congr rfl
        intro Y hY
        rw [normalized_member_card flag X Y hY]
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ (normalized_card _ _)
  have hc : (∑ ds ∈ codes flag X, (ds.length+1)) ≤ 2*X.card*(X.card+1) := by
    calc
      _ = ∑ _ds ∈ codes flag X, (X.card+1) := by
        apply sum_congr rfl
        intro ds hds
        rw [code_length flag X ds hds]
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ (codes_card _ _)
  exact Nat.add_le_add (Nat.add_le_add_left hf _) hc

def groupWork (flag : Bool) (L : Finset (Finset G)) : ℕ :=
  ∑ Y ∈ L, (keyWork flag Y + L.card*(Y.card+1))

theorem groupWork_le (flag : Bool) (X : Finset G) (L : Finset (Finset G))
    (hs : ∀ Y ∈ L, C X = C Y) (m : ℕ) (hm : L.card ≤ m) :
    groupWork flag L ≤ m*(keyCap X.card + m*(X.card+1)) := by
  calc
    _ ≤ ∑ _Y ∈ L, (keyCap X.card + m*(X.card+1)) := by
      apply sum_le_sum
      intro Y hy
      have hc := same_size (hs Y hy)
      rw [hc]
      exact Nat.add_le_add (keyWork_le _ _) (Nat.mul_le_mul_right _ hm)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ hm

theorem table_groupWork (flag : Bool) (X : Finset G) (hx : X.Nonempty) :
    let L := integerEnumerate (supp X) (C X) (poolSlack X) (freeBudget X)
    let m := (supp X).card + (supp X).card^2 * 2^freeBudget X
    groupWork flag L ≤ m*(keyCap X.card + m*(X.card+1)) := by
  obtain ⟨hs,_,hm⟩ := integer_enumeration_16B X hx
  exact groupWork_le flag X _ hs _ hm

end PhaseRecovery.LinearPool
#print axioms PhaseRecovery.LinearPool.keyWork_le
#print axioms PhaseRecovery.LinearPool.table_groupWork
