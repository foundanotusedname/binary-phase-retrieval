import Pilot.PhaseRecovery.InputTable

open Finset
namespace PhaseRecovery.LinearPool
variable {G : Type*} [AddCommGroup G] [LinearOrder G]

theorem input_count (X : Finset G) : X.card ≤ (supp X).card := by
  rcases X.eq_empty_or_nonempty with e|⟨a,ha⟩
  · simp [e]
  · have h : X.image (fun x => x-a) ⊆ supp X := by
      intro d hd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      exact pair_diff ha hx
    have e := card_le_card h
    rw [card_image_of_injective _ (by intro x y he; exact sub_left_injective he)] at e
    exact e

theorem table_entry (X : Finset G) (d : G) : C X d ≤ (supp X).card :=
  (card_filter_le _ _).trans (input_count X)

theorem input_subtotals (X : Finset G) (I J : Finset G) (hi : I ⊆ supp X) (hj : J ⊆ supp X) :
    let s := (supp X).card
    (∑ d ∈ I, C X d * (if d = 0 then 0 else C X d-1)) ≤ s*s^2 ∧
    (∑ d ∈ I, if d = 0 then 0 else C X d * width X d) ≤ s*s^2 ∧
    (∑ u ∈ I, ∑ v ∈ J, C X u*C X v*C X (u-v)) ≤ s*(s*s^3) := by
  let s := (supp X).card
  have hl {Y : Finset G} (hy : Y ⊆ supp X) (f : G → ℕ) (a : ℕ) (hf : ∀ i, f i ≤ a) :
      (∑ i ∈ Y, f i) ≤ s*a := by
    calc
      _ ≤ ∑ _i ∈ Y, a := sum_le_sum fun i _ => hf i
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ (card_le_card hy)
  refine ⟨hl hi _ _ ?_,hl hi _ _ ?_,hl hi _ _ ?_⟩
  · intro d
    rw [pow_two]
    exact Nat.mul_le_mul (table_entry X d) (by split <;> have := table_entry X d <;> omega)
  · intro d
    split
    · exact Nat.zero_le _
    · rw [pow_two]
      exact Nat.mul_le_mul (table_entry X d) (card_filter_le _ _)
  · intro u
    apply hl hj
    intro v
    rw [pow_succ,pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul (table_entry X u) (table_entry X v)) (table_entry X _)

/-- Charge a full search for each membership and lookup, including failed
matches. A difference table is formed by quadratic insertion in a flat list. -/
def setupWork (S V : Finset G) (T : G → ℕ) : ℕ :=
  let s := S.card
  let L := forced V T
  let I := V \ L
  let R := rows V I
  let c := V.card
  let a := (supp V).card
  let u := I.card
  let r := R.card
  2*(c^2+1)^2 + c*a*(Scan.rowCost c + 3*s + c + 6) + c*(c+1) + a*(u^2+1) +
    r*(Scan.rowCost L.card+3*s+1+u*(2*(L.card+1)+1)) + (r+u+1)^2 + r*u

def setupCap (s : ℕ) :=
  2*(s^2+1)^2 + s*s^2*(Scan.rowCost s + 3*s + s + 6) + s*(s+1) + s^2*(s^2+1) +
    s^2*(Scan.rowCost s+3*s+1+s*(2*(s+1)+1)) + (s^2+s+1)^2 + s^2*s

theorem setup_le (S V : Finset G) (T : G → ℕ) (hv : V.card ≤ S.card) :
    setupWork S V T ≤ setupCap S.card := by
  have hl : (forced V T).card ≤ S.card := (card_filter_le _ _).trans hv
  have hu : (V \ forced V T).card ≤ S.card := (card_le_card sdiff_subset).trans hv
  have ha : (supp V).card ≤ S.card^2 := (table_size V).trans (by gcongr)
  have hr : (rows V (V \ forced V T)).card ≤ S.card^2 := (card_le_card sdiff_subset).trans ha
  unfold setupWork setupCap Scan.rowCost
  dsimp only
  gcongr

def preparation (S : Finset G) (T : G → ℕ) (k : ℕ) :=
  ∑ p ∈ S ×ˢ S,
    let V := candidatePool S p.1 p.2
    (Scan.anchor S p.1 p.2).2 + 3*S.card + 2 +
      if T 0 ≤ V.card ∧ V.card ≤ T 0 + k then setupWork S V T else 0

def prepCap (s : ℕ) := s^2 * (s*(2*(s+1)+1+1)+3*s+2+setupCap s)

theorem preparation_le (S : Finset G) (T : G → ℕ) (k : ℕ) : preparation S T k ≤ prepCap S.card := by
  let s := S.card
  calc
    _ ≤ ∑ _p ∈ S ×ˢ S, (s*(2*(s+1)+1+1)+3*s+2+setupCap s) := by
      unfold preparation
      apply sum_le_sum
      intro p _
      dsimp only
      apply Nat.add_le_add
      · simp [Scan.anchor,Scan.select,Scan.cost,s]
      · split
        · exact setup_le _ _ _ (candidate_size _ _ _)
        · exact Nat.zero_le _
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_product,← pow_two]; rfl

end PhaseRecovery.LinearPool
#print axioms PhaseRecovery.LinearPool.input_subtotals
#print axioms PhaseRecovery.LinearPool.preparation_le
