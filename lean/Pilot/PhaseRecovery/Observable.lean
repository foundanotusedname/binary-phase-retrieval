import Pilot.PhaseRecovery.CyclicEnergy
import Pilot.PhaseRecovery.GoodPool

open Finset
namespace PhaseRecovery
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The intersection S ∩ (d + S), represented by a filter on the input support. -/
def width (X : Finset G) (d : G) := ((supp X).filter fun x => x-d ∈ supp X).card

def edgeNumber (X : Finset G) := X.card * (X.card - 1)

def widthSum (X : Finset G) := ∑ d ∈ supp X, if d = 0 then 0 else C X d * width X d

/-- The subtraction is taken only after summing all displacements. -/
def H₀ (X : Finset G) := widthSum X + 2 * edgeNumber X + E X - 2 * X.card * edgeNumber X

def H (X : Finset G) := min (M X) (H₀ X)

theorem width_pool (X : Finset G) (a b : G) : (pool X a b).card = width X (b-a) := by
  unfold width
  refine card_bij' (fun x _ => x-a) (fun y _ => y+a) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨h₁,h₂⟩ := pool_iff.mp hx
    exact mem_filter.mpr ⟨h₁,by change x-a-(b-a) ∈ supp X; rwa [show x-a-(b-a)=x-b by abel]⟩
  · intro y hy
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
    apply pool_iff.mpr
    change y+a-a ∈ supp X ∧ y+a-b ∈ supp X
    rwa [add_sub_cancel_right,show y+a-b=y-(b-a) by abel,and_iff_right h₁]
  · intro x _; exact sub_add_cancel x a
  · intro y _; exact add_sub_cancel_right y a

theorem pool_width_total (X : Finset G) :
    sumEdges X (fun a b => (pool X a b).card) = widthSum X := by
  rw [edge_by_diff,widthSum]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d=0
  · simp [hd,edgeCost]
  · have hne (a : G) : a ≠ a+d := fun he => hd (by simpa using (add_left_cancel
      (show a+d=a+0 by rw [add_zero]; exact he.symm)))
    simp only [edgeCost,if_neg (hne _),width_pool,add_sub_cancel_left,if_neg hd,
      sum_const,Nat.nsmul_eq_mul,C]

theorem pool_decompose {X : Finset G} {a b : G} (ha : a ∈ X) (hb : b ∈ X) :
    (ghost X a b).card + 2 * X.card = (pool X a b).card + (sumStarts X (a+b)).card := by
  let R := X.image (fun y => a+b-y)
  have hR (x : G) : x ∈ R ↔ a+b-x ∈ X := by
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      simpa only [sub_sub_cancel] using hy
    · intro hx
      exact mem_image.mpr ⟨_,hx,sub_sub_cancel _ _⟩
  have sub : X ∪ R ⊆ pool X a b := by
    intro x hx
    apply pool_iff.mpr
    rcases mem_union.mp hx with h|h
    · exact ⟨pair_diff ha h,pair_diff hb h⟩
    · have hy := (hR x).mp h
      rw [show x-a=b-(a+b-x) by abel,show x-b=a-(a+b-x) by abel]
      exact ⟨pair_diff hy hb,pair_diff hy ha⟩
  have gh : ghost X a b = pool X a b \ (X ∪ R) := by
    ext x
    simp only [ghost,mem_filter,mem_sdiff,mem_union,hR,not_or]
  have inter : X ∩ R = sumStarts X (a+b) := by
    ext x
    simp only [sumStarts,mem_inter,mem_filter,hR]
  have hc : R.card = X.card := card_image_of_injective _ sub_right_injective
  have hu := card_union_add_card_inter X R
  rw [hc,inter] at hu
  rw [gh]
  have hs := card_sdiff_add_card_eq_card sub
  omega

omit [AddCommGroup G] in
theorem edges_add (X : Finset G) (f g : G → G → ℕ) :
    sumEdges X (fun a b => f a b + g a b) = sumEdges X f + sumEdges X g := by
  unfold sumEdges
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by by_cases h : a=b <;> simp [edgeCost,h]

theorem starts_mass (X : Finset G) :
    (∑ a ∈ X, ∑ b ∈ X, (sumStarts X (a+b)).card) + X.card = E X + 2*X.card^2 := by
  refine Eq.trans (congrArg (· + X.card) ?_) (Switch.pair_energy X)
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [sumStarts,card_filter]
  refine sum_congr rfl fun x _ => ?_
  have he (y : G) : x+y = a+b ↔ a+b-x = y := by rw [sub_eq_iff_eq_add,add_comm y x,eq_comm]
  simp only [he,sum_ite_eq]

theorem off_diagonal_starts (X : Finset G) :
    sumEdges X (fun a b => (sumStarts X (a+b)).card) ≤ 2 * edgeNumber X + E X := by
  let r := fun (a b : G) => (sumStarts X (a+b)).card
  have h (a : G) (ha : a ∈ X) : (∑ b ∈ X, edgeCost r a b) + 1 ≤ ∑ b ∈ X, r a b := by
    have h₀ : 0 < r a a := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,by simpa using ha⟩⟩
    have h₁ : (∑ b ∈ X, if a=b then (1:ℕ) else 0) = 1 := by rw [sum_ite_eq,if_pos ha]
    rw [← h₁,← sum_add_distrib]
    refine sum_le_sum fun b _ => ?_
    by_cases he : a=b
    · subst b; simp [edgeCost]; exact h₀
    · simp [edgeCost,he]
  have hh := sum_le_sum h
  rw [sum_add_distrib,← card_eq_sum_ones] at hh
  have he : edgeNumber X + X.card = X.card^2 := by
    rw [edgeNumber,Nat.mul_sub,mul_one,pow_two]
    have : X.card ≤ X.card*X.card := by nlinarith
    omega
  have hm := starts_mass X
  change sumEdges X r ≤ 2 * edgeNumber X + E X
  change sumEdges X r + X.card ≤ ∑ a ∈ X, ∑ b ∈ X, r a b at hh
  unfold r at hh ⊢
  omega

theorem ghost_width_bound (X : Finset G) :
    totalGhost X + 2*X.card*edgeNumber X ≤ widthSum X + 2*edgeNumber X + E X := by
  let f := fun a b => (ghost X a b).card
  let g := fun a b => (pool X a b).card
  let r := fun (a b : G) => (sumStarts X (a+b)).card
  have he : sumEdges X (fun a b => f a b + 2*X.card) = sumEdges X (fun a b => g a b + r a b) := by
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    by_cases h : a=b
    · simp only [edgeCost,if_pos h]
    · simp only [edgeCost,if_neg h]; exact pool_decompose ha hb
  rw [edges_add X f (fun _ _ => 2*X.card),edges_add X g r,sumEdges_const] at he
  change totalGhost X + edgeNumber X * (2*X.card) = sumEdges X g + sumEdges X r at he
  unfold g r at he
  rw [pool_width_total,mul_comm (edgeNumber X)] at he
  have h := off_diagonal_starts X
  omega

theorem H₀_exact (X : Finset G) : H₀ X + 2*X.card*edgeNumber X = widthSum X + 2*edgeNumber X + E X :=
  Nat.sub_add_cancel ((Nat.le_add_left _ _).trans (ghost_width_bound X))

theorem ghost_le_H (X : Finset G) : totalGhost X ≤ H X := by
  refine le_min (ghost_bound X) ?_
  have h := ghost_width_bound X
  rw [← H₀_exact] at h
  exact Nat.le_of_add_le_add_right h

theorem H_congr {X Z : Finset G} (h : C X = C Z) : H X = H Z := by
  unfold H H₀ widthSum width edgeNumber
  rw [M_congr h,E_congr h,same_size h,same_supp h,h]

theorem excess_sum_H (X : Finset G) :
    sumDistinct X (excess X) ≤ (X.card-2)*(2*H X+E X) :=
  (excess_sum X).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (ghost_le_H X)) _))

theorem alignment_H (X Z : Finset G) (hc : C X = C Z) (t : ℕ)
    (ht : ∀ Y, Rep Z Y → t ≤ (X \ Y).card) :
    t * (X.card*(X.card-1)*(X.card-2) - H X) ≤ (X.card-2)*(2*H X+E X) := by
  have h := alignment_raw X Z hc t ht
  have hz := ghost_le_H Z
  rw [← H_congr hc] at hz
  rw [mul_comm t,Nat.sub_mul,Nat.sub_le_iff_le_add,mul_assoc (X.card*(X.card-1))]
  exact h.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (ghost_le_H X)) _)) (Nat.mul_le_mul_right t hz))

theorem good_anchors_H (X : Finset G) (hn : 3 ≤ X.card) :
    ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, (a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
      X.card * (X.card-1) * excess X a b c ≤ 2*H X+E X := by
  by_contra! h
  let N := X.card * (X.card-1)
  let K := 2*H X + E X
  have hsum : sumDistinct X (fun _ _ _ => K+1) ≤ N * sumDistinct X (excess X) := by
    unfold sumDistinct
    simp only [mul_sum]
    refine sum_le_sum fun a ha => sum_le_sum fun b hb => sum_le_sum fun c hc => ?_
    by_cases hd : a ≠ b ∧ a ≠ c ∧ b ≠ c
    · simp only [onDistinct,if_pos hd]
      exact h a ha b hb c hc hd
    · simp [onDistinct,hd]
  rw [sumDistinct_two X (fun _ _ => K+1),sumEdges_const] at hsum
  have hN : 0 < N := Nat.mul_pos (by omega) (by omega)
  have hlt : (X.card-2)*(N*K) < (X.card-2)*(N*(K+1)) :=
    Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (by omega) hN) (by omega)
  apply Nat.not_le_of_gt hlt
  apply hsum.trans
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left N (excess_sum_H X)


end PhaseRecovery
#print axioms PhaseRecovery.ghost_le_H
#print axioms PhaseRecovery.alignment_H

