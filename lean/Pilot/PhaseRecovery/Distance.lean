import Pilot.PhaseRecovery.Energy
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
For arbitrary additive abelian groups, inject excess sum representations
and excess nonzero differences into the same family of witnesses counted by E.
A fixed missing point then yields the first local distance bound of ENERGY §4.
-/

open Finset

namespace PhaseRecovery

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Starting points of ordered pairs in a given sum fibre. -/
def sumStarts (X : Finset G) (s : G) : Finset G := X.filter fun x => s-x ∈ X

namespace Distance

private def starts (X : Finset G) (d : G) : Finset G := X.filter fun x => x+d ∈ X

private def extras (X : Finset G) (a c : G) : Finset G :=
  if a = c then ∅ else (starts X (c-a)).erase a

private def bad (X : Finset G) : Finset (Σ _ : G, Σ _ : G, G) :=
  X.sigma fun a => X.sigma fun c => extras X a c

private theorem card_bad (X : Finset G) : (bad X).card = E X := by
  simp only [bad, card_sigma, E]
  refine sum_congr rfl fun a ha => sum_congr rfl fun c hc => ?_
  by_cases h : a = c
  · simp [extras, h]
  · rw [extras, if_neg h, if_neg h, card_erase_of_mem]
    · rfl
    · exact mem_filter.mpr ⟨ha, by simpa using hc⟩

private theorem mem_bad {X : Finset G} {a c z : G}
    (ha : a ∈ X) (hc : c ∈ X) (hac : a ≠ c)
    (hza : z ≠ a) (hz : z ∈ X) (hzc : z + (c-a) ∈ X) :
    (⟨a, ⟨c, z⟩⟩ : Σ _ : G, Σ _ : G, G) ∈ bad X := by
  refine mem_sigma.mpr ⟨ha, mem_sigma.mpr ⟨hc, ?_⟩⟩
  change z ∈ extras X a c
  rw [extras, if_neg hac]
  exact mem_erase.mpr ⟨hza, mem_filter.mpr ⟨hz, hzc⟩⟩

omit [AddCommGroup G] in
private theorem card_erase_lb (S : Finset G) (x : G) :
    S.card - 1 ≤ (S.erase x).card := by
  by_cases h : x ∈ S
  · exact (card_erase_of_mem h).symm.le
  · rw [erase_eq_of_not_mem h]
    exact Nat.sub_le _ _

/-- Nonzero difference fibres, with the original start removed. -/
theorem diff_excess_sq (X Y : Finset G) (b : G) (hb : b ∉ Y) :
    ∑ y ∈ Y, (C X (y-b) - 1)^2 ≤ E X := by
  let S := fun y : G => starts X (y-b)
  let D : Finset (Σ _ : G, Σ _ : G, G) :=
    Y.sigma fun y => (S y).sigma fun a => (S y).erase a
  calc
    _ ≤ D.card := by
      simp only [D, card_sigma]
      refine sum_le_sum fun y _ => ?_
      change ((S y).card - 1)^2 ≤ _
      calc
        _ ≤ (S y).card * ((S y).card - 1) := by
          rw [sq]
          exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ = ∑ _a ∈ S y, ((S y).card - 1) := (sum_const_nat fun _ _ => rfl).symm
        _ ≤ _ := sum_le_sum fun a _ => card_erase_lb _ _
    _ ≤ (bad X).card := by
      refine card_le_card_of_injOn
        (fun p => ⟨p.2.1, ⟨p.2.1 + (p.1-b), p.2.2⟩⟩) ?_ ?_
      · rintro ⟨y, a, z⟩ hp
        simp only [D, S, starts, mem_sigma, mem_filter, mem_erase] at hp
        obtain ⟨hy, ⟨ha, hac⟩, hza, hz, hzc⟩ := hp
        have hne : y ≠ b := by rintro rfl; exact hb hy
        apply mem_bad ha hac _ hza hz
        · simpa using hzc
        · simpa [sub_eq_zero, eq_comm] using hne
      · rintro ⟨y, a, z⟩ _ ⟨w, c, u⟩ _ he
        simp only [Sigma.mk.injEq, heq_eq_eq] at he
        obtain ⟨rfl, h, rfl⟩ := he
        have : y = w := sub_left_inj.mp (add_left_cancel h)
        subst w
        rfl
    _ = _ := card_bad X

/-- Each pair of starts in a sum fibre, with equal and swapped pairs
discarded, injects into the ordered excess difference witnesses. -/
theorem sum_excess_sq (X Y : Finset G) (b : G) :
    ∑ y ∈ Y, ((sumStarts X (b+y)).card - 2)^2 ≤ E X := by
  let S := fun y : G => sumStarts X (b+y)
  let D : Finset (Σ _ : G, Σ _ : G, G) :=
    Y.sigma fun y => (S y).sigma fun a => ((S y).erase a).erase (b+y-a)
  calc
    _ ≤ D.card := by
      simp only [D, card_sigma]
      refine sum_le_sum fun y _ => ?_
      change ((S y).card - 2)^2 ≤ _
      calc
        _ ≤ (S y).card * ((S y).card - 2) := by
          rw [sq]
          exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ = ∑ _a ∈ S y, ((S y).card - 2) := (sum_const_nat fun _ _ => rfl).symm
        _ ≤ _ := by
          refine sum_le_sum fun a _ => ?_
          have h₁ := card_erase_lb (S y) a
          have h₂ := card_erase_lb ((S y).erase a) (b+y-a)
          omega
    _ ≤ (bad X).card := by
      refine card_le_card_of_injOn
        (fun p => ⟨p.2.1, ⟨p.2.2, b + p.1 - p.2.2⟩⟩) ?_ ?_
      · rintro ⟨y, a, x⟩ hp
        simp only [D, S, sumStarts, mem_sigma, mem_filter, mem_erase] at hp
        obtain ⟨_, ⟨ha, ha'⟩, hxc, hxa, hx, hx'⟩ := hp
        apply mem_bad ha hx hxa.symm _ hx'
        · rwa [show b+y-x+(x-a) = b+y-a by abel]
        · intro he
          apply hxc
          change b+y-x = a at he
          rw [← he]
          abel
      · rintro ⟨y, a, z⟩ _ ⟨w, c, u⟩ _ he
        simp only [Sigma.mk.injEq, heq_eq_eq] at he
        obtain ⟨rfl, rfl, h⟩ := he
        have : y = w := add_left_cancel (sub_left_inj.mp h)
        subst w
        rfl
    _ = _ := card_bad X

/-- For a missing point b of Z, every common point belongs to one
of the indicated sum or difference fibres of X. -/
theorem common_le (X Z : Finset G) (hc : C X = C Z)
    (b : G) (hb : b ∈ Z \ X) :
    (X ∩ Z).card ≤ ∑ y ∈ X \ Z, (C X (y-b) + (sumStarts X (b+y)).card) := by
  obtain ⟨hbz, hbx⟩ := mem_sdiff.mp hb
  let D := fun y => starts X (y-b) ∪ sumStarts X (b+y)
  have hsub : X ∩ Z ⊆ (X \ Z).biUnion D := by
    intro a ha
    have ⟨hax, haz⟩ := mem_inter.mp ha
    let d := a-b
    have hba : b+d = a := by simp [d]
    have lt : (starts (X ∩ Z) d).card < (starts Z d).card := by
      apply card_lt_card
      refine ⟨?_, ?_⟩
      · intro u hu
        obtain ⟨hux, hu'⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨(mem_inter.mp hux).2, (mem_inter.mp hu').2⟩
      · intro h
        have hw : b ∈ starts Z d := mem_filter.mpr ⟨hbz, by rwa [hba]⟩
        exact hbx (mem_inter.mp (mem_filter.mp (h hw)).1).1
    change _ < C Z d at lt
    rw [← hc] at lt
    change _ < (starts X d).card at lt
    have hex : (starts X d \ starts (X ∩ Z) d).Nonempty :=
      sdiff_nonempty.mpr fun h => (not_le.mpr lt) (card_le_card h)
    obtain ⟨u, hu⟩ := hex
    obtain ⟨hux, hum⟩ := mem_sdiff.mp hu
    obtain ⟨huX, hvX⟩ := mem_filter.mp hux
    apply mem_biUnion.mpr
    by_cases huZ : u ∈ Z
    · have hvZ : u+d ∉ Z := fun hv =>
        hum (mem_filter.mpr ⟨mem_inter.mpr ⟨huX, huZ⟩, mem_inter.mpr ⟨hvX, hv⟩⟩)
      refine ⟨u+d, mem_sdiff.mpr ⟨hvX, hvZ⟩, mem_union.mpr (Or.inr ?_)⟩
      refine mem_filter.mpr ⟨hax, ?_⟩
      change b + (u+d) - a ∈ X
      rwa [show b + (u+d) - a = u by dsimp [d]; abel]
    · refine ⟨u, mem_sdiff.mpr ⟨huX, huZ⟩, mem_union.mpr (Or.inl ?_)⟩
      refine mem_filter.mpr ⟨hax, ?_⟩
      change a + (u-b) ∈ X
      rwa [show a + (u-b) = u+d by dsimp [d]; abel]
  exact (card_le_card hsub).trans
    (card_biUnion_le.trans (sum_le_sum fun _ _ => card_union_le _ _))

omit [AddCommGroup G] [DecidableEq G] in
private theorem cs (Y : Finset G) (f : G → ℕ) (e : ℕ) (hf : ∑ y ∈ Y, (f y)^2 ≤ e) :
    (∑ y ∈ Y, f y)^2 ≤ Y.card * e := by
  have h := sum_mul_sq_le_sq_mul_sq Y (fun _ => (1 : ℕ)) f
  simp only [one_mul, one_pow, ← card_eq_sum_ones] at h
  exact h.trans (Nat.mul_le_mul_left _ hf)

/-- The first inequality in (5) for a singleton on one side. -/
theorem point_bound (X Y : Finset G) (b : G) (hb : b ∉ Y) :
    ((∑ y ∈ Y, (C X (y-b) + (sumStarts X (b+y)).card)) - 3 * Y.card)^2
      ≤ 4 * Y.card * E X := by
  let f := fun y => C X (y-b) - 1
  let g := fun y => (sumStarts X (b+y)).card - 2
  have h₁ := cs Y f (E X) (diff_excess_sq X Y b hb)
  have h₂ := cs Y g (E X) (sum_excess_sq X Y b)
  have h₃ : (∑ y ∈ Y, (C X (y-b) + (sumStarts X (b+y)).card)) ≤
      (∑ y ∈ Y, f y) + (∑ y ∈ Y, g y) + 3 * Y.card := by
    have ht : 3 * Y.card = ∑ _y ∈ Y, 3 := by simp [mul_comm]
    rw [ht, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    dsimp only [f, g]
    omega
  refine (Nat.pow_le_pow_left (Nat.sub_le_iff_le_add.mpr h₃) 2).trans ?_
  generalize (∑ y ∈ Y, f y) = m at h₁ ⊢
  generalize (∑ y ∈ Y, g y) = k at h₂ ⊢
  rcases le_total m k with h | h
  · calc
      _ ≤ (k+k)^2 := Nat.pow_le_pow_left (Nat.add_le_add_right h _) _
      _ = 4 * k^2 := by ring
      _ ≤ _ := by rw [mul_assoc 4]; exact Nat.mul_le_mul_left _ h₂
  · calc
      _ ≤ (m+m)^2 := Nat.pow_le_pow_left (Nat.add_le_add_left h _) _
      _ = 4 * m^2 := by ring
      _ ≤ _ := by rw [mul_assoc 4]; exact Nat.mul_le_mul_left _ h₁

end Distance

/-- Local distance obstruction for distinct homometric sets, with
truncated natural subtraction. The chosen missing point lies in Z ∖ X. -/
theorem local_distance (X Z : Finset G) (hc : C X = C Z) (hne : X ≠ Z) :
    (X.card - 4 * (X \ Z).card)^2 ≤ 4 * (X \ Z).card * E X := by
  have hz (A : Finset G) : C A 0 = A.card := by
    unfold C
    rw [filter_true_of_mem (fun x hx => by simpa using hx)]
  have he : X.card = Z.card := by rw [← hz X, ← hz Z, hc]
  obtain ⟨b, hb⟩ := sdiff_nonempty.mpr
    (show ¬ Z ⊆ X from fun h => hne (eq_of_subset_of_card_le h he.le).symm)
  have hb' : b ∉ X \ Z := fun h => (mem_sdiff.mp hb).2 (mem_sdiff.mp h).1
  have hw := Distance.common_le X Z hc b hb
  have hsplit := card_sdiff_add_card_inter X Z
  refine le_trans (Nat.pow_le_pow_left ?_ 2) (Distance.point_bound X (X \ Z) b hb')
  omega

end PhaseRecovery
#print axioms PhaseRecovery.Distance.diff_excess_sq
#print axioms PhaseRecovery.Distance.sum_excess_sq
#print axioms PhaseRecovery.Distance.common_le
#print axioms PhaseRecovery.Distance.point_bound
#print axioms PhaseRecovery.local_distance
