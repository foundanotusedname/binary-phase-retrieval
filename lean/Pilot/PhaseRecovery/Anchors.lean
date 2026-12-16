import Pilot.PhaseRecovery.Energy
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset

namespace PhaseRecovery
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Equivalent representatives, with either choice of orientation. -/
def Congruent (X Z : Finset G) : Prop :=
  ∃ w : G, X = Z.image (fun z => w + z) ∨ X = Z.image (fun z => w - z)

def thirdPool (A : Finset G) (a b c : G) : Finset G :=
  pool A a b ∩ pool A a c

theorem diff_mem_iff {X : Finset G} {d : G} :
    d ∈ supp X ↔ 0 < C X d := by
  rw [C, card_pos, supp]
  constructor
  · rintro h
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact ⟨x, mem_filter.mpr ⟨hx, by simpa using hy⟩⟩
  · rintro ⟨x,hx⟩
    obtain ⟨h,m⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨(x,x+d),mem_product.mpr ⟨h,m⟩,by simp⟩

theorem pool_iff {X : Finset G} {a b x : G} :
    x ∈ pool X a b ↔ x - a ∈ supp X ∧ x - b ∈ supp X := by
  have h (u : G) :
      x ∈ (supp X).image (fun d => u+d) ↔ x-u ∈ supp X := by
    constructor
    · intro hm
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
      simpa using hd
    · intro hm
      exact mem_image.mpr ⟨x-u,hm,by abel⟩
  rw [pool, mem_inter, h, h]

theorem pair_diff {X : Finset G} {a b : G} (ha : a ∈ X) (hb : b ∈ X) :
    b - a ∈ supp X := mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩

theorem pool_contains {X : Finset G} {a b c : G}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) : X ⊆ thirdPool X a b c := by
  intro x hx
  exact mem_inter.mpr ⟨pool_iff.mpr ⟨pair_diff ha hx,pair_diff hb hx⟩,
    pool_iff.mpr ⟨pair_diff ha hx,pair_diff hc hx⟩⟩

/-- ENERGY (2). An injection into the starting points of the displacement b-c,
with c explicitly removed. -/
theorem three_anchor_bound {X : Finset G} {a b c : G}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) :
    (thirdPool X a b c).card - X.card ≤
      (ghost X a b).card + (ghost X a c).card + (C X (b-c) - 1) := by
  let D := thirdPool X a b c \ X
  let W := ghost X a b ∪ ghost X a c
  let R := X.filter (fun y => y+(b-c) ∈ X)
  have hs : c ∈ R := mem_filter.mpr ⟨hc,by simpa using hb⟩
  have h : (D \ W).card ≤ (R.erase c).card := by
    apply card_le_card_of_injOn (fun x => a+c-x)
    · intro x hx
      obtain ⟨hd,hw⟩ := mem_sdiff.mp hx
      obtain ⟨hp,hn⟩ := mem_sdiff.mp hd
      obtain ⟨hp₁,hp₂⟩ := mem_inter.mp hp
      apply mem_erase.mpr
      refine ⟨?_, mem_filter.mpr ⟨?_,?_⟩⟩
      · intro he
        apply hn
        have hax : x = a := by
          have := sub_eq_iff_eq_add.mp he
          exact (add_left_cancel (a := c) (by rw [← this,add_comm a c])).symm
        rwa [hax]
      · by_contra hf
        exact hw (mem_union.mpr (.inr (mem_filter.mpr ⟨hp₂,hn,hf⟩)))
      · rw [show a+c-x+(b-c) = a+b-x by abel]
        by_contra hf
        exact hw (mem_union.mpr (.inl (mem_filter.mpr ⟨hp₁,hn,hf⟩)))
    · intro x _ y _ he
      exact sub_right_injective he
  rw [card_erase_of_mem hs] at h
  have hD : D ⊆ W ∪ (D \ W) := by
    intro x hx
    by_cases hw : x ∈ W
    · exact mem_union_left _ hw
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hw⟩)
  rw [← card_sdiff (pool_contains ha hb hc)]
  exact (card_le_card hD).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) h))

def edgeCost (f : G → G → ℕ) (a b : G) : ℕ := if a = b then 0 else f a b

def sumEdges (X : Finset G) (f : G → G → ℕ) : ℕ :=
  ∑ a ∈ X, ∑ b ∈ X, edgeCost f a b

def onDistinct (f : G → G → G → ℕ) (a b c : G) : ℕ :=
  if a ≠ b ∧ a ≠ c ∧ b ≠ c then f a b c else 0

def sumDistinct (X : Finset G) (f : G → G → G → ℕ) : ℕ :=
  ∑ a ∈ X, ∑ b ∈ X, ∑ c ∈ X, onDistinct f a b c

omit [AddCommGroup G] in
theorem row_constant (X : Finset G) {a b : G} (ha : a ∈ X) (hb : b ∈ X)
    (f : G → G → ℕ) :
    (∑ c ∈ X, onDistinct (fun i j _ => f i j) a b c) =
      (X.card-2) * edgeCost f a b := by
  by_cases h : a = b
  · simp [h,onDistinct,edgeCost]
  have hf : X.filter (fun c => a ≠ b ∧ a ≠ c ∧ b ≠ c) = (X.erase a).erase b := by
    ext c
    simp only [mem_filter,mem_erase]
    grind
  simp only [onDistinct,edgeCost, if_neg h]
  rw [← sum_filter, hf, sum_const, Nat.nsmul_eq_mul,
    card_erase_of_mem (mem_erase.mpr ⟨Ne.symm h,hb⟩), card_erase_of_mem ha]
  rfl

omit [AddCommGroup G] in
theorem sumDistinct_two (X : Finset G) (f : G → G → ℕ) :
    sumDistinct X (fun i j _ => f i j) = (X.card-2) * sumEdges X f := by
  unfold sumDistinct sumEdges
  rw [mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b hb => row_constant X ha hb f

omit [AddCommGroup G] in
theorem sumDistinct_swap (X : Finset G) (f : G → G → ℕ) :
    sumDistinct X (fun i _ k => f i k) = (X.card-2) * sumEdges X f := by
  rw [← sumDistinct_two]
  unfold sumDistinct
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => ?_
  simp only [onDistinct]
  grind

omit [AddCommGroup G] in
theorem sumDistinct_rotate (X : Finset G) (f : G → G → ℕ) :
    sumDistinct X (fun _ j k => f j k) = (X.card-2) * sumEdges X f := by
  rw [← sumDistinct_two]
  unfold sumDistinct
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun a _ => ?_
  simp only [onDistinct]
  grind

omit [AddCommGroup G] in
theorem sumEdges_const (X : Finset G) (k : ℕ) :
    sumEdges X (fun _ _ => k) = X.card * (X.card-1) * k := by
  unfold sumEdges
  rw [mul_assoc, ← Nat.nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun a ha => ?_
  have hf : X.filter (fun b => a ≠ b) = X.erase a := by
    ext b
    simp only [mem_filter,mem_erase]
    grind
  simp only [edgeCost, show ∀ b, (if a = b then 0 else k) = (if a ≠ b then k else 0) from fun b => by split <;> simp_all]
  rw [← sum_filter,hf,sum_const,card_erase_of_mem ha, Nat.nsmul_eq_mul]


def totalGhost (X : Finset G) : ℕ := sumEdges X (fun a b => (ghost X a b).card)
def excess (X : Finset G) (a b c : G) := (thirdPool X a b c).card - X.card

theorem excess_sum (X : Finset G) :
    sumDistinct X (excess X) ≤ (X.card - 2) * (2 * totalGhost X + E X) := by
  let g := fun a b => (ghost X a b).card
  let e := fun b c => C X (b-c) - 1
  have he : sumEdges X e = E X := by
    unfold sumEdges E
    rw [sum_comm]
    refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => ?_
    simp only [edgeCost,e,eq_comm]
  rw [two_mul,mul_add,mul_add,← he]
  change _ ≤ (X.card-2)*sumEdges X g + (X.card-2)*sumEdges X g + (X.card-2)*sumEdges X e
  rw [← sumDistinct_rotate X e]
  conv_rhs => lhs; lhs; rw [← sumDistinct_two]
  rw [← sumDistinct_swap X g]
  unfold sumDistinct
  simp only [← sum_add_distrib]
  refine sum_le_sum fun a ha => sum_le_sum fun b hb => sum_le_sum fun c hc => ?_
  by_cases h : a ≠ b ∧ a ≠ c ∧ b ≠ c
  · simp only [onDistinct,if_pos h]
    exact three_anchor_bound ha hb hc
  · simp [onDistinct,h]

omit [AddCommGroup G] in
theorem sumDistinct_rows (X : Finset G) (f : G → G → G → ℕ) :
    sumEdges X (fun a b => ∑ c ∈ X, onDistinct f a b c) = sumDistinct X f := by
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h : a = b
  · simp [edgeCost,h,onDistinct]
  · simp [edgeCost,h]

theorem edge_by_diff (X : Finset G) (f : G → G → ℕ) :
    sumEdges X f =
    ∑ d ∈ supp X, ∑ a ∈ X.filter (fun a => a+d ∈ X), edgeCost f a (a+d) := by
  let D : G × G → G := fun p => p.2-p.1
  let F : G × G → ℕ := fun p => edgeCost f p.1 p.2
  have h : ∀ p ∈ X ×ˢ X, D p ∈ supp X := fun p hp => mem_image_of_mem _ hp
  have hX : sumEdges X f = ∑ p ∈ X ×ˢ X, F p := by
    rw [sum_product]
    rfl
  rw [hX, ← sum_fiberwise_of_maps_to h F]
  refine sum_congr rfl fun d _ => sum_bij' (fun p _ => p.1) (fun a _ => (a,a+d)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ hp
    simp only [mem_filter,mem_product,D] at hp
    change a ∈ X.filter (fun x => x+d ∈ X)
    rw [← hp.2]
    exact mem_filter.mpr ⟨hp.1.1, by simpa using hp.1.2⟩
  · intro a ha
    exact mem_filter.mpr ⟨mem_product.mpr (mem_filter.mp ha), by simp [D]⟩
  · rintro ⟨a,b⟩ hp
    change (a,a+d) = (a,b)
    rw [← (mem_filter.mp hp).2]
    simp [D]
  · intros
    rfl
  · rintro ⟨a,b⟩ hp
    change F (a,b) = edgeCost f a (a+d)
    rw [← (mem_filter.mp hp).2]
    simp [D,F]

theorem same_supp {X Z : Finset G} (hc : C X = C Z) : supp X = supp Z := by
  ext d
  rw [diff_mem_iff, diff_mem_iff, hc]

theorem same_size {X Z : Finset G} (hc : C X = C Z) : X.card = Z.card := by
  have h (A : Finset G) : C A 0 = A.card := by
    unfold C
    rw [filter_true_of_mem (by intro a ha; simpa using ha)]
  rw [← h X,← h Z,hc]

omit [AddCommGroup G] [DecidableEq G] in
theorem compare_fibers (X Z : Finset G) (f g : G → ℕ) (k : ℕ) (he : X.card = Z.card)
    (h : ∀ x ∈ X, ∀ z ∈ Z, k ≤ f x + g z) :
    X.card * k ≤ (∑ x ∈ X, f x) + ∑ z ∈ Z, g z := by
  by_cases hx : X.card = 0
  · simp [hx]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hx)
  have hp : (∑ x ∈ X, ∑ _z ∈ Z, k) ≤ ∑ x ∈ X, ∑ z ∈ Z, (f x + g z) :=
    sum_le_sum fun x hx => sum_le_sum fun z hz => h x hx z hz
  simpa only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul, ← mul_sum, he, mul_add] using hp

/-- Matching ordered pairs by their directed displacement, in summed form. -/
theorem compare_edges (X Z : Finset G) (f g : G → G → ℕ) (k : ℕ) (hc : C X = C Z)
    (h : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ∀ u ∈ Z, ∀ v ∈ Z, b-a = v-u → k ≤ f a b + g u v) :
    X.card * (X.card-1) * k ≤ sumEdges X f + sumEdges Z g := by
  rw [← sumEdges_const,edge_by_diff,edge_by_diff,edge_by_diff,← same_supp hc,
    ← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  by_cases he : d = 0
  · simp [he,edgeCost]
  have hn (a : G) : a ≠ a+d := fun h => he (by simpa using (add_left_cancel (a := a)
    (show a + d = a + 0 by rw [add_zero]; exact h.symm ) : d = 0))
  simp only [edgeCost,if_neg (hn _),sum_const,Nat.nsmul_eq_mul]
  apply compare_fibers _ _ _ _ _ (congrFun hc d)
  intro a ha u hu
  exact h a (mem_filter.mp ha).1 (a+d) (mem_filter.mp ha).2 (hn a)
    u (mem_filter.mp hu).1 (u+d) (mem_filter.mp hu).2 (by simp)

end PhaseRecovery

