import Pilot.PhaseRecovery.Uniqueness

open Finset
namespace PhaseRecovery
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The pool used by the algorithm only needs the support of the table. -/
def candidatePool (S : Finset G) (q r : G) : Finset G :=
  S.filter fun z => z-q ∈ S ∧ z-r ∈ S

theorem pool_normalize (X : Finset G) (a b c : G) :
    candidatePool (supp X) (b-a) (c-a) = (thirdPool X a b c).image (fun x => -a+x) := by
  ext z
  rw [candidatePool,mem_filter,mem_image]
  constructor
  · rintro ⟨hz,hb,hc⟩
    refine ⟨a+z,?_,by abel⟩
    rw [thirdPool,mem_inter,pool_iff,pool_iff,show a+z-a=z by abel,
      show a+z-b=z-(b-a) by abel,show a+z-c=z-(c-a) by abel]
    exact ⟨⟨hz,hb⟩,hz,hc⟩
  · rintro ⟨x,hx,rfl⟩
    rw [thirdPool,mem_inter,pool_iff,pool_iff] at hx
    rw [show -a+x-(b-a) = x-b by abel,show -a+x-(c-a) = x-c by abel,
      show -a+x = x-a by abel]
    exact ⟨hx.1.1,hx.1.2,hx.2.2⟩

/-- A genuine ordered triple attaining the average bound. -/
theorem good_anchors (X : Finset G) (hn : 3 ≤ X.card) :
    ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, (a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
      X.card * (X.card-1) * excess X a b c ≤ 2*M X+E X := by
  by_contra! h
  let N := X.card * (X.card-1)
  let K := 2*M X + E X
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
  exact Nat.mul_le_mul_left N (excess_sum_M X)

/-- At the 15A threshold the one-pass test already suffices. -/
theorem one_pass_bound {n m e s : ℕ} (hn : 3 ≤ n) (hm : 256^2*m^2 ≤ n^5)
    (he : n*e ≤ m) (hs : n*(n-1)*s ≤ 2*m+e) :
    4*s*e < (n-(s^2+4*s))^2 := by
  have hp : 0 < n := by omega
  have he' : e ≤ m := (Nat.le_mul_of_pos_left e hp).trans he
  have hb : n^2*s ≤ 6*m := by
    calc
      _ = n*n*s := by ring
      _ ≤ n*(2*(n-1))*s := Nat.mul_le_mul_right s (Nat.mul_le_mul_left _ (by omega))
      _ = 2*(n*(n-1)*s) := by ring
      _ ≤ 6*m := by omega
  have ha : 16*s^2 ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n^4 from pow_pos hp _)
    calc
      _ = 16*(n^2*s)^2 := by ring
      _ ≤ 16*(6*m)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
      _ = 576*m^2 := by ring
      _ ≤ n^5 := by omega
      _ = n^4*n := by ring
  have ha' : s ≤ s^2 := by nlinarith
  have hr : n^2 ≤ 4*(n-(s^2+4*s))^2 := by
    rw [show 4*(n-(s^2+4*s))^2 = (2*(n-(s^2+4*s)))^2 by ring]
    exact Nat.pow_le_pow_left (by omega) _
  by_contra! ht
  have hh : n^5 ≤ 96*m^2 := by
    calc
      _ = n^3*n^2 := by ring
      _ ≤ n^3*(4*(4*s*e)) := Nat.mul_le_mul_left _ (by omega)
      _ = 16*((n^2*s)*(n*e)) := by ring
      _ ≤ 16*((6*m)*m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hb he)
      _ = 96*m^2 := by ring
  have hp' : 0 < n^5 := pow_pos hp _
  omega

theorem good_candidate (X : Finset G) (hn : 3 ≤ X.card)
    (hm : 256^2*M X^2 ≤ X.card^5) :
    ∃ q ∈ supp X, ∃ r ∈ supp X, ∃ a : G,
      let V := candidatePool (supp X) q r
      let Y := X.image (fun x => a+x)
      Y ⊆ V ∧ 4*(V \ Y).card*E Y < (Y.card-((V \ Y).card^2+4*(V \ Y).card))^2 := by
  obtain ⟨a,ha,b,hb,c,hc,_,hs⟩ := good_anchors X hn
  refine ⟨b-a,pair_diff ha hb,c-a,pair_diff ha hc,-a,?_⟩
  dsimp only
  rw [pool_normalize]
  have hsub := image_mono (f := fun x => -a+x) (pool_contains ha hb hc)
  refine ⟨hsub,?_⟩
  rw [card_sdiff hsub,card_image_of_injective _ (add_right_injective (-a)),
    card_image_of_injective _ (add_right_injective (-a)), E_congr (C_shift X (-a))]
  exact one_pass_bound hn hm (nE_le_M X) hs

end PhaseRecovery

