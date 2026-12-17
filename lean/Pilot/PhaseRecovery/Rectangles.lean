import Pilot.PhaseRecovery.PairCollisions
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Finset
namespace PhaseRecovery.Rectangle
variable {G : Type*} [DecidableEq G]

def common (W : Finset G) (P : Finset (G × G)) (u v : G) :=
  W.filter fun y => (u,y) ∈ P ∧ (v,y) ∈ P

def col (W : Finset G) (P : Finset (G × G)) (y : G) := W.filter fun u => (u,y) ∈ P

def rects (W : Finset G) (P : Finset (G × G)) :=
  ((W ×ˢ W) ×ˢ (W ×ˢ W)).filter fun z =>
    (z.1.1,z.2.1) ∈ P ∧ (z.1.2,z.2.1) ∈ P ∧ (z.1.1,z.2.2) ∈ P ∧ (z.1.2,z.2.2) ∈ P

theorem count_col (W : Finset G) (P : Finset (G × G)) (hp : P ⊆ W ×ˢ W) :
    ∑ y ∈ W, (col W P y).card = P.card := by
  have he : ((W ×ˢ W).filter fun z => z ∈ P) = P := by
    ext z; rw [mem_filter,and_iff_right_of_imp (fun h => hp h)]
  conv => rhs; rw [← he,card_filter,sum_product]
  simp only [col,card_filter]
  rw [sum_comm]

theorem count_common (W : Finset G) (P : Finset (G × G)) :
    (∑ z ∈ W ×ˢ W, (common W P z.1 z.2).card) = ∑ y ∈ W, (col W P y).card^2 := by
  simp only [common,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have he : ((W ×ˢ W).filter fun z => (z.1,y) ∈ P ∧ (z.2,y) ∈ P) = col W P y ×ˢ col W P y := by
    ext z; simp only [mem_filter,mem_product,col]; tauto
  rw [← card_filter,he,card_product,sq]

theorem count_rects (W : Finset G) (P : Finset (G × G)) :
    (rects W P).card = ∑ z ∈ W ×ˢ W, (common W P z.1 z.2).card^2 := by
  rw [rects,card_filter,sum_product]
  refine sum_congr rfl fun z _ => ?_
  rw [← card_filter]
  have he : ((W ×ˢ W).filter fun q => (z.1,q.1) ∈ P ∧ (z.2,q.1) ∈ P ∧ (z.1,q.2) ∈ P ∧ (z.2,q.2) ∈ P) =
      common W P z.1 z.2 ×ˢ common W P z.1 z.2 := by
    ext q; simp only [common,mem_product,mem_filter]; tauto
  rw [he,card_product,sq]

private theorem sq_count {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, (f i)^2 := by
  simpa only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,Nat.cast_id] using
    sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℕ)) f

theorem lower (W : Finset G) (P : Finset (G × G)) (hp : P ⊆ W ×ˢ W) :
    P.card^4 ≤ W.card^4 * (rects W P).card := by
  have h1 := sq_count W (fun y => (col W P y).card)
  have h2 := sq_count (W ×ˢ W) (fun z => (common W P z.1 z.2).card)
  rw [count_col W P hp,← count_common] at h1
  rw [card_product,← count_rects] at h2
  calc
    _ = (P.card^2)^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left h1 2
    _ = W.card^2*(∑ z ∈ W ×ˢ W, (common W P z.1 z.2).card)^2 := by rw [mul_pow]
    _ ≤ _ := Nat.mul_le_mul_left (W.card^2) h2
    _ = _ := by ring

end PhaseRecovery.Rectangle
#print axioms PhaseRecovery.Rectangle.lower
