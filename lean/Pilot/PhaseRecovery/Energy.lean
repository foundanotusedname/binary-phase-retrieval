import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
Directed correlations and ordered triple collisions in an arbitrary
decidable additive abelian group. No assumption on torsion is used.
-/

namespace PhaseRecovery

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def C (A : Finset G) (d : G) : ℕ := (A.filter fun a => a + d ∈ A).card

def E (A : Finset G) : ℕ :=
  ∑ a ∈ A, ∑ b ∈ A, if a = b then 0 else C A (b - a) - 1

def supp (A : Finset G) : Finset G := (A ×ˢ A).image fun p => p.2 - p.1

def pool (A : Finset G) (a b : G) : Finset G :=
  ((supp A).image fun d => a + d) ∩ ((supp A).image fun d => b + d)

def ghost (A : Finset G) (a b : G) : Finset G :=
  (pool A a b).filter fun x => x ∉ A ∧ a + b - x ∉ A

def triples (A : Finset G) : Finset (G × G × G) := A ×ˢ A ×ˢ A

def ts (p : G × G × G) : G := p.1 + p.2.1 + p.2.2

def orbit3 (p : G × G × G) : Finset (G × G × G) :=
  let (a,b,c) := p
  {(a,b,c), (a,c,b), (b,a,c), (b,c,a), (c,a,b), (c,b,a)}

def collisions (A : Finset G) : Finset ((G × G × G) × G × G × G) :=
  (triples A ×ˢ triples A).filter fun p =>
    ts p.1 = ts p.2 ∧ p.2 ∉ orbit3 p.1

/-- Ordered collisions of equal sums, excluding all permutations. -/
def M (A : Finset G) : ℕ := (collisions A).card

/-- A decoder from ordered collisions gives an upper bound for any family
of witnesses indexed by two anchors. -/
private theorem count_by_decoder {T : Type*} [DecidableEq T] (A : Finset G)
    (s : G → G → Finset T)
    (f : (G × G × G) × G × G × G → G × G × T)
    (h : ∀ a ∈ A, ∀ b ∈ A, ∀ x ∈ s a b, ∃ p ∈ collisions A, f p = (a,b,x)) :
    (∑ a ∈ A, ∑ b ∈ A, (s a b).card) ≤ M A := by
  let u : Finset (Σ _ : G, Σ _ : G, T) := A.sigma fun a => A.sigma fun b => s a b
  let g : (G × G × G) × G × G × G → (Σ _ : G, Σ _ : G, T) :=
    fun p => ⟨(f p).1, (f p).2.1, (f p).2.2⟩
  have hsub : u ⊆ (collisions A).image g := by
    rintro ⟨a,b,x⟩ hmem
    simp only [u, mem_sigma] at hmem
    obtain ⟨p,hp,hp'⟩ := h a hmem.1 b hmem.2.1 x hmem.2.2
    exact mem_image.mpr ⟨p,hp,by simp only [g, hp']⟩
  simpa only [u,card_sigma,M] using (card_le_card hsub).trans card_image_le

/-- Append the same third entry to both sides of a nontrivial pair
collision. The two starting points of the equal displacements and the
appended point are all recoverable from the result. -/
theorem nE_le_M (A : Finset G) : A.card * E A ≤ M A := by
  let s := fun a b : G => if a = b then (∅ : Finset (G × G)) else
    A ×ˢ ((A.filter fun x => x + (b - a) ∈ A).erase a)
  have he : A.card * E A = ∑ a ∈ A, ∑ b ∈ A, (s a b).card := by
    simp only [E, mul_sum]
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    have hm : a ∈ A.filter fun x => x + (b - a) ∈ A :=
      mem_filter.mpr ⟨ha,by simpa using hb⟩
    by_cases hab : a = b
    · simp [s, hab]
    · simp only [s, hab, if_false, card_product, card_erase_of_mem hm, C]
  rw [he]
  refine count_by_decoder A s
    (fun p => (p.1.1,p.2.1,p.1.2.2,p.2.2.1)) ?_
  rintro a ha b hb ⟨z,x⟩ h
  by_cases hab : a = b
  · simp [s,hab] at h
  simp only [s,hab,if_false,mem_product,mem_erase,mem_filter] at h
  obtain ⟨hz,hxa,hx,hy⟩ := h
  refine ⟨((a,x+(b-a),z),b,x,z), ?_, rfl⟩
  simp only [collisions, triples, mem_filter, mem_product,ts]
  refine ⟨⟨⟨ha,hy,hz⟩,hb,hx,hz⟩,by abel,?_⟩
  simp only [orbit3, mem_insert, mem_singleton, Prod.mk.injEq]
  rintro (h|h|h|h|h|h) <;> first
    | exact hab h.1.symm
    | exact hxa h.2.1
    | exact hxa (h.2.1.trans h.2.2)
    | exact hab (h.2.2.symm.trans h.1.symm)

private theorem edge_repr {A : Finset G} {a x : G}
    (hx : x ∈ (supp A).image fun d => a + d) :
    ∃ u ∈ A, ∃ v ∈ A, x = a + (u - v) := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨v,u⟩,hv,rfl⟩ := mem_image.mp hd
  exact ⟨u,(mem_product.mp hv).2,v,(mem_product.mp hv).1,rfl⟩

/-- Every false point outside both reflected copies determines an
ordered non-permutation collision. The decoder recovers both anchors
and the false point, so witnesses need not be chosen canonically. -/
theorem ghost_bound (A : Finset G) :
    (∑ a ∈ A, ∑ b ∈ A, if a = b then 0 else (ghost A a b).card) ≤ M A := by
  let s := fun a b => if a = b then ∅ else ghost A a b
  have he (a b : G) : (if a = b then 0 else (ghost A a b).card) = (s a b).card := by
    by_cases h : a = b <;> simp [s, h]
  simp only [he]
  refine count_by_decoder A s
    (fun p => (p.1.1,p.2.1,p.1.1 + (p.1.2.1 - p.2.2.2))) ?_
  intro a ha b hb x hx
  by_cases hab : a = b
  · simp [s,hab] at hx
  simp only [s,hab,if_false,ghost,pool,mem_filter,mem_inter] at hx
  obtain ⟨⟨ha',hb'⟩,hx,hx'⟩ := hx
  obtain ⟨u,hu,v,hv,h1⟩ := edge_repr ha'
  obtain ⟨w,hw,t,ht,h2⟩ := edge_repr hb'
  refine ⟨((a,u,t),b,w,v),?_,by simp only [h1]⟩
  simp only [collisions, triples, mem_filter, mem_product,ts]
  refine ⟨⟨⟨ha,hu,ht⟩,hb,hw,hv⟩,?_,?_⟩
  · calc
      a + u + t = x + t + v := by rw [h1]; abel
      _ = b + w + v := by rw [h2]; abel
  · have hw' : w ≠ a := by
      intro h
      apply hx'
      rw [h2,h,show a+b-(b+(a-t)) = t by abel]
      exact ht
    have hv' : v ≠ a := by
      intro h
      apply hx
      rw [h1,h,show a+(u-a) = u by abel]
      exact hu
    simp only [orbit3, mem_insert, mem_singleton, Prod.mk.injEq]
    rintro (h|h|h|h|h|h) <;> first
      | exact hab h.1.symm
      | exact hw' h.2.1
      | exact hv' h.2.2

/-- The difference multiplicity also counts ordered pairs. -/
theorem card_edge_fiber (A : Finset G) (d : G) :
    ((A ×ˢ A).filter fun p => p.2 - p.1 = d).card = C A d := by
  unfold C
  refine card_bij' (fun p _ => p.1) (fun a _ => (a,a+d)) ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ h
    simp only [mem_filter,mem_product] at h
    change a ∈ A.filter fun x => x + d ∈ A
    rw [← h.2]
    exact mem_filter.mpr ⟨h.1.1,by simpa using h.1.2⟩
  · intro a h
    exact mem_filter.mpr ⟨mem_product.mpr (mem_filter.mp h),by simp⟩
  · rintro ⟨a,b⟩ h
    have hd := (mem_filter.mp h).2
    change (a,a+d) = (a,b)
    rw [← hd]
    simp
  · intro a _
    rfl

/-- Group a sum over edges according to their displacements. -/
theorem sum_over_differences (A : Finset G) (f : G → ℕ) :
    (∑ p ∈ A ×ˢ A, f (p.2 - p.1)) = ∑ d ∈ supp A, C A d * f d := by
  have h : ∀ p ∈ A ×ˢ A, p.2 - p.1 ∈ supp A :=
    fun p hp => mem_image.mpr ⟨p,hp,rfl⟩
  rw [← sum_fiberwise_of_maps_to (g := fun p : G × G => p.2-p.1) h]
  refine sum_congr rfl fun d _ => ?_
  calc
    _ = ∑ _p ∈ (A ×ˢ A).filter (fun p => p.2-p.1 = d), f d :=
      sum_congr rfl fun p hp => congrArg f (mem_filter.mp hp).2
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_edge_fiber]

theorem E_table (A : Finset G) :
    E A = ∑ d ∈ supp A, C A d * (if d = 0 then 0 else C A d - 1) := by
  rw [← sum_over_differences A (fun d => if d = 0 then 0 else C A d - 1),
    sum_product]
  simp only [E,sub_eq_zero,eq_comm]

/-- Total ordered triple energy including permutations. -/
def tripleEnergy (A : Finset G) : ℕ :=
  ((triples A ×ˢ triples A).filter fun p => ts p.1 = ts p.2).card

private theorem reorder_energy (A : Finset G) :
    tripleEnergy A =
    (((A ×ˢ A) ×ˢ (A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun p =>
      p.2.2.2 - p.2.2.1 = (p.1.2 - p.1.1) - (p.2.1.2 - p.2.1.1)).card := by
  unfold tripleEnergy
  refine card_bij'
    (fun p _ => ((p.1.1,p.2.1),(p.2.2.1,p.1.2.1),(p.2.2.2,p.1.2.2)))
    (fun p _ => ((p.1.1,p.2.1.2,p.2.2.2),p.1.2,p.2.1.1,p.2.2.1)) ?_ ?_ ?_ ?_
  · rintro ⟨⟨a,x,z⟩,b,y,w⟩ h
    simp only [mem_filter,triples,mem_product,ts] at h ⊢
    obtain ⟨⟨⟨ha,hx,hz⟩,hb,hy,hw⟩,he⟩ := h
    refine ⟨⟨⟨ha,hb⟩,⟨hy,hx⟩,hw,hz⟩,?_⟩
    calc
      z - w = (a+x+z) - (a+x+w) := by abel
      _ = _ := by rw [he]; abel
  · rintro ⟨⟨a,b⟩,⟨y,x⟩,w,z⟩ h
    simp only [mem_filter,triples,mem_product,ts] at h ⊢
    obtain ⟨⟨⟨ha,hb⟩,⟨hy,hx⟩,hw,hz⟩,he⟩ := h
    refine ⟨⟨⟨ha,hx,hz⟩,hb,hy,hw⟩,?_⟩
    calc
      a+x+z = (z-w) + (a+x+w) := by abel
      _ = _ := by rw [he]; abel
  · intro _ _; rfl
  · intro _ _; rfl

theorem tripleEnergy_table (A : Finset G) :
    tripleEnergy A =
      ∑ u ∈ supp A, ∑ v ∈ supp A, C A u * C A v * C A (u - v) := by
  calc
    tripleEnergy A =
        ∑ p ∈ A ×ˢ A, ∑ q ∈ A ×ˢ A, C A ((p.2-p.1) - (q.2-q.1)) := by
      rw [reorder_energy,card_filter,sum_product]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_product]
      refine sum_congr rfl fun q _ => ?_
      rw [← card_edge_fiber,card_filter]
    _ = ∑ u ∈ supp A, C A u *
        (∑ q ∈ A ×ˢ A, C A (u - (q.2-q.1))) :=
      sum_over_differences A (fun u => ∑ q ∈ A ×ˢ A, C A (u - (q.2-q.1)))
    _ = _ := by
      refine sum_congr rfl fun u _ => ?_
      rw [sum_over_differences A (fun v => C A (u - v)),mul_sum]
      simp only [mul_assoc]

omit [AddCommGroup G] in
private theorem orbit3_count (a b c : G) :
    (orbit3 (a,b,c)).card + ((if a = b then 3 else 0) +
      (if a = c then 3 else 0) + (if b = c then 3 else 0)) =
      6 + (if a = b then (if a = c then 4 else 0) else 0) := by
  by_cases hab : a = b
  · subst b
    by_cases hac : a = c
    · subst c; simp [orbit3]
    · simp [orbit3,card_insert_eq_ite,hac,Ne.symm hac]
  by_cases hac : a = c
  · subst c; simp [orbit3, card_insert_eq_ite, hab, Ne.symm hab]
  by_cases hbc : b = c
  · subst c; simp [orbit3, card_insert_eq_ite, hab, Ne.symm hab]
  simp [orbit3,card_insert_eq_ite,hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc]

omit [AddCommGroup G] in
theorem permutation_count (A : Finset G) :
    (∑ p ∈ triples A, (orbit3 p).card) + 9 * A.card ^ 2 = 6 * A.card ^ 3 + 4 * A.card := by
  have h (a b : G) (ha : a ∈ A) (hb : b ∈ A) :
      (∑ c ∈ A, (orbit3 (a,b,c)).card) +
        ((if a = b then A.card * 3 else 0) + 3 + 3) =
        A.card * 6 + (if a = b then 4 else 0) := by
    have hs := sum_congr (s₁ := A) rfl (fun c _ => orbit3_count a b c)
    by_cases hab : a = b
    · subst b
      simpa [sum_add_distrib,sum_ite_eq,ha] using hs
    · simpa [sum_add_distrib,sum_ite_eq,ha,hb,hab] using hs
  have h' (a : G) (ha : a ∈ A) :
      (∑ b ∈ A, ∑ c ∈ A, (orbit3 (a,b,c)).card) +
        (A.card * 3 + A.card * 3 + A.card * 3) =
        A.card * (A.card * 6) + 4 := by
    simpa [sum_add_distrib,sum_ite_eq,ha] using
      sum_congr (s₁ := A) rfl (fun b hb => h a b ha hb)
  have hs := sum_congr (s₁ := A) rfl h'
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at hs
  simp only [triples,sum_product]
  convert hs using 1 <;> ring

private theorem orbit3_subset {A : Finset G} {p : G × G × G} (hp : p ∈ triples A) :
    orbit3 p ⊆ (triples A).filter fun q => ts p = ts q := by
  rcases p with ⟨a,b,c⟩
  simp only [triples,mem_product] at hp
  obtain ⟨ha,hb,hc⟩ := hp
  intro q hq
  simp only [orbit3,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [mem_filter,triples,mem_product,ha,hb,hc,true_and,ts] <;> abel

/-- Partition the ordered triple energy according to whether the
second triple is obtained by a permutation of the first. -/
theorem tripleEnergy_partition (A : Finset G) :
    M A + (∑ p ∈ triples A, (orbit3 p).card) = tripleEnergy A := by
  unfold M collisions tripleEnergy
  rw [card_filter, sum_product, card_filter, sum_product, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have h : ((triples A).filter fun q => q ∈ orbit3 p) = orbit3 p := by
    ext q
    exact mem_filter.trans
      ⟨And.right,fun hq => ⟨(mem_filter.mp (orbit3_subset hp hq)).1,hq⟩⟩
  rw [← h,card_filter,← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : q ∈ orbit3 p
  · simp [hq,(mem_filter.mp (orbit3_subset hp hq)).2]
  · simp [hq]

/-- Subtraction-free version of the observable third collision count.
All arithmetic is in the naturals, including the cases of size 0 or 1. -/
theorem M_table (A : Finset G) :
    M A + (6 * A.card ^ 3 + 4 * A.card) =
      (∑ u ∈ supp A, ∑ v ∈ supp A, C A u * C A v * C A (u - v)) +
        9 * A.card ^ 2 := by
  rw [← permutation_count, ← add_assoc, tripleEnergy_partition, tripleEnergy_table]

private theorem support_from_C {X Z : Finset G} (hc : C X = C Z) :
    supp X = supp Z := by
  have h (A : Finset G) (d : G) : d ∈ supp A ↔ 0 < C A d := by
    rw [← card_edge_fiber,card_pos]
    exact mem_image.trans ⟨fun ⟨p,hp,e⟩ => ⟨p,mem_filter.mpr ⟨hp,e⟩⟩,
      fun ⟨p,hp⟩ => ⟨p,mem_filter.mp hp⟩⟩
  ext d
  rw [h,h,hc]

theorem E_congr {X Z : Finset G} (hc : C X = C Z) : E X = E Z := by
  rw [E_table,E_table,support_from_C hc,hc]

theorem M_congr {X Z : Finset G} (hc : C X = C Z) : M X = M Z := by
  have h0 (A : Finset G) : C A 0 = A.card := by
    unfold C
    exact congrArg Finset.card (filter_true_of_mem fun a ha => by simpa using ha)
  have hn : X.card = Z.card := by simpa only [h0] using congrFun hc 0
  have h := M_table X
  rw [support_from_C hc,hc,hn] at h
  exact Nat.add_right_cancel (h.trans (M_table Z).symm)


end PhaseRecovery
