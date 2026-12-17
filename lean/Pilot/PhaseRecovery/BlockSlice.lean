import Pilot.PhaseRecovery.BlockEndpoints
import Pilot.PhaseRecovery.Sidon

open Finset
namespace PhaseRecovery.Blocks

abbrev Index := ℕ × ℕ × ℕ
abbrev Trip := ℤ × ℤ × ℤ

def cell (τ : ℕ → Fin 3) (p : Index) : Finset Trip :=
  low false (τ p.1) ×ˢ low false (τ p.2.1) ×ˢ low false (τ p.2.2)

def high (r : ℕ) (p : Index) : ℤ := offset r p.1 + offset r p.2.1 + offset r p.2.2

def liftTrip (r : ℕ) (p : Index) (x : Trip) : Trip :=
  (offset r p.1+x.1,offset r p.2.1+x.2.1,offset r p.2.2+x.2.2)

theorem ts_lift (r : ℕ) (p : Index) (x : Trip) : ts (liftTrip r p x) = high r p + ts x := by
  simp only [ts,liftTrip,high]
  abel

theorem sum_assemble (r : ℕ) (τ : ℕ → Fin 3) (f : ℤ → ℕ) :
    ∑ x ∈ assemble false r τ, f x =
    ∑ i ∈ range r, ∑ a ∈ low false (τ i), f (offset r i+a) := by
  rw [assemble,sum_biUnion (disjoint_tiles _ _ _)]
  exact sum_congr rfl fun i _ => sum_image (add_right_injective _).injOn

theorem sum_trip (r : ℕ) (τ : ℕ → Fin 3) (f : Trip → ℕ) :
    ∑ x ∈ triples (assemble false r τ), f x =
    ∑ p ∈ triples (range r), ∑ a ∈ cell τ p, f (liftTrip r p a) := by
  simp only [triples,cell,sum_product,liftTrip]
  simp_rw [sum_assemble]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [sum_comm (s := low false (τ j)) (t := range r)]
  rw [sum_comm]

theorem low_sum {τ : ℕ → Fin 3} {p : Index} {x : Trip} (hx : x ∈ cell τ p) :
    0 ≤ ts x ∧ ts x ≤ 39 := by
  simp only [cell,mem_product] at hx
  have h₁ := range_low _ _ _ hx.1
  have h₂ := range_low _ _ _ hx.2.1
  have h₃ := range_low _ _ _ hx.2.2
  unfold ts
  omega

theorem high_orbit (r : ℕ) {p q : Index} (hp : p ∈ triples (range r)) (hq : q ∈ triples (range r)) :
    high r p = high r q ↔ q ∈ orbit3 p := by
  rcases p with ⟨a,b,c⟩
  rcases q with ⟨d,e,f⟩
  simp only [triples,mem_product,mem_range] at hp hq
  constructor
  · intro he
    simp only [high,offset] at he
    have hperm := Direct.mark_perm r a b c d e f hp.1 hp.2.1 hp.2.2 hq.1 hq.2.1 hq.2.2 (by omega)
    have hh := Direct.orbit_of_perm (a := a) (b := b) (c := c) (d := d) (e := e) (f := f)
      (by simpa using hperm.map (fun x : ℕ => (x:ℤ)))
    simpa only [orbit3,mem_insert,mem_singleton,Prod.mk.injEq,Nat.cast_inj] using hh
  · intro he
    simp only [orbit3,mem_insert,mem_singleton] at he
    rcases he with h|h|h|h|h|h <;> rw [h] <;> simp only [high] <;> abel

theorem separated {r : ℕ} {τ : ℕ → Fin 3} {p q : Index} (hp : p ∈ triples (range r))
    (hq : q ∈ triples (range r)) {x y : Trip} (hx : x ∈ cell τ p) (hy : y ∈ cell τ q) :
    ts (liftTrip r p x) = ts (liftTrip r q y) ↔ q ∈ orbit3 p ∧ ts x = ts y := by
  have h₁ := low_sum hx
  have h₂ := low_sum hy
  rw [ts_lift,ts_lift,← high_orbit r hp hq]
  simp only [high,offset]
  omega

def lowCount (τ : ℕ → Fin 3) (p q : Index) : ℕ :=
  ∑ x ∈ cell τ p, ∑ y ∈ cell τ q, if ts x = ts y then 1 else 0

theorem slice (r : ℕ) (τ : ℕ → Fin 3) :
    tripleEnergy (assemble false r τ) = ∑ p ∈ triples (range r), ∑ q ∈ triples (range r),
      if q ∈ orbit3 p then lowCount τ p q else 0 := by
  rw [tripleEnergy,card_filter,sum_product,sum_trip r τ]
  refine sum_congr rfl fun p hp => ?_
  simp_rw [sum_trip r τ]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  by_cases h : q ∈ orbit3 p
  · rw [if_pos h,lowCount]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    simp only [separated hp hq hx hy,h,true_and]
  · rw [if_neg h]
    refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
    exact if_neg fun he => h ((separated hp hq hx hy).mp he).1

def rowCount (τ : ℕ → Fin 3) (p : Index) (t : ℤ) :=
  ∑ y ∈ cell τ p, if t = ts y then 1 else 0

theorem row_swap (τ : ℕ → Fin 3) (a b c : ℕ) (t : ℤ) :
    rowCount τ (a,b,c) t = rowCount τ (b,a,c) t := by
  simp only [rowCount,cell,sum_product,ts]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
  split <;> split <;> omega

theorem row_tail (τ : ℕ → Fin 3) (a b c : ℕ) (t : ℤ) :
    rowCount τ (a,b,c) t = rowCount τ (a,c,b) t := by
  simp only [rowCount,cell,sum_product,ts]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
  split <;> split <;> omega

theorem row_perm (τ : ℕ → Fin 3) {p q : Index} (h : q ∈ orbit3 p) (t : ℤ) :
    rowCount τ p t = rowCount τ q t := by
  rcases p with ⟨a,b,c⟩
  simp only [orbit3,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact row_tail _ _ _ _ _
  · exact row_swap _ _ _ _ _
  · exact (row_swap τ a b c t).trans (row_tail τ b a c t)
  · exact (row_tail τ a b c t).trans (row_swap τ a c b t)
  · exact ((row_tail τ a b c t).trans (row_swap τ a c b t)).trans (row_tail τ c a b t)

theorem orbit_formula (r : ℕ) (τ : ℕ → Fin 3) :
    tripleEnergy (assemble false r τ) =
      ∑ p ∈ triples (range r), (orbit3 p).card * lowCount τ p p := by
  rw [slice]
  refine sum_congr rfl fun p hp => ?_
  have hs : (triples (range r)).filter (fun q => q ∈ orbit3 p) = orbit3 p := by
    ext q
    rw [mem_filter]
    refine and_iff_right_of_imp ?_
    rcases p with ⟨a,b,c⟩
    simp only [triples,mem_product] at hp
    intro hq
    simp only [orbit3,mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [triples,mem_product] <;> tauto
  rw [← sum_filter,hs]
  refine sum_const_nat fun q hq => ?_
  unfold lowCount
  refine sum_congr rfl fun x _ => ?_
  exact (row_perm τ hq (ts x)).symm

end PhaseRecovery.Blocks
#print axioms PhaseRecovery.Blocks.slice
#print axioms PhaseRecovery.Blocks.orbit_formula

