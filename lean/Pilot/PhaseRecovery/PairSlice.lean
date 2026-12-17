import Pilot.PhaseRecovery.BlockSlice

open Finset
namespace PhaseRecovery.Blocks

abbrev PIndex := ℕ × ℕ
abbrev Pair := ℤ × ℤ

def pairCell (τ : ℕ → Fin 3) (p : PIndex) := low false (τ p.1) ×ˢ low false (τ p.2)

def liftPair (r : ℕ) (p : PIndex) (x : Pair) := (offset r p.1+x.1,offset r p.2+x.2)

def ps (x : Pair) := x.1 + x.2

def energy2 (X : Finset ℤ) := ∑ x ∈ X ×ˢ X, ∑ y ∈ X ×ˢ X, if ps y = ps x then 1 else 0

theorem E_partition (X : Finset ℤ) : energy2 X + X.card = E X + 2*X.card^2 := by
  have h := sum_congr (s₁ := X) rfl (fun _ hx => sum_congr (s₁ := X) rfl
    (fun _ hy => pairCollision_row hx hy))
  simp only [sum_add_distrib] at h
  have hp := pairOrbit_sum X
  rw [← pairCollisions_eq_E,pairCollisions,card_filter]
  simp only [energy2,sum_product,ps]
  omega

theorem sum_pair (r : ℕ) (τ : ℕ → Fin 3) (f : Pair → ℕ) :
    ∑ x ∈ assemble false r τ ×ˢ assemble false r τ, f x =
    ∑ p ∈ range r ×ˢ range r, ∑ a ∈ pairCell τ p, f (liftPair r p a) := by
  simp only [pairCell,sum_product,liftPair]
  simp_rw [sum_assemble]
  exact sum_congr rfl fun i _ => sum_comm

set_option maxHeartbeats 2400000 in
theorem high_two (r : ℕ) {p q : PIndex} (hp : p ∈ range r ×ˢ range r) (hq : q ∈ range r ×ˢ range r) :
    offset r p.1 + offset r p.2 = offset r q.1 + offset r q.2 ↔ q ∈ pairOrbit p.1 p.2 := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  obtain ⟨hc,hd⟩ := mem_product.mp hq
  simp only [mem_range] at ha hb hc hd
  simp only [pairOrbit,mem_insert,mem_singleton,Prod.mk.injEq]
  constructor
  · intro he
    unfold offset at he
    have hm : Direct.mark r a + Direct.mark r a + Direct.mark r b =
        Direct.mark r a + Direct.mark r c + Direct.mark r d := by omega
    have hperm : [a,b].Perm [c,d] := (Direct.mark_perm r a a b a c d ha ha hb ha hc hd hm).cons_inv
    have hm' := hperm.mem_iff.mp (show a ∈ [a,b] by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm'
    rcases hm' with h|h
    · subst c
      have e : b=d := by simpa using hperm.cons_inv
      exact Or.inl ⟨rfl,e.symm⟩
    · subst d
      have g : [a,b].Perm [a,c] := hperm.trans (List.Perm.swap _ _ _)
      have e : b=c := by simpa using g.cons_inv
      exact Or.inr ⟨e.symm,rfl⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact add_comm _ _

theorem separate_two {r : ℕ} {τ : ℕ → Fin 3} {p q : PIndex}
    (hp : p ∈ range r ×ˢ range r) (hq : q ∈ range r ×ˢ range r)
    {x y : Pair} (hx : x ∈ pairCell τ p) (hy : y ∈ pairCell τ q) :
    ps (liftPair r q y) = ps (liftPair r p x) ↔ q ∈ pairOrbit p.1 p.2 ∧ ps y = ps x := by
  have h₁ := range_low _ _ _ (mem_product.mp hx).1
  have h₂ := range_low _ _ _ (mem_product.mp hx).2
  have h₃ := range_low _ _ _ (mem_product.mp hy).1
  have h₄ := range_low _ _ _ (mem_product.mp hy).2
  rw [← high_two r hp hq]
  simp only [ps,liftPair,offset]
  omega

def value2 (a b : Fin 3) :=
  let S := low false a ×ˢ low false b
  ∑ x ∈ S, ∑ y ∈ S, if ps y = ps x then 1 else 0

theorem orbit_two (r : ℕ) (τ : ℕ → Fin 3) :
    energy2 (assemble false r τ) = ∑ i ∈ range r, ∑ j ∈ range r,
      (pairOrbit i j).card * value2 (τ i) (τ j) := by
  rw [energy2,sum_pair,← sum_product' ]
  refine sum_congr rfl fun p hp => ?_
  simp_rw [sum_pair]
  rw [sum_comm]
  have hs : ((range r ×ˢ range r).filter fun q => q ∈ pairOrbit p.1 p.2) = pairOrbit p.1 p.2 := by
    ext q
    rw [mem_filter]
    refine and_iff_right_of_imp ?_
    intro hq
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    simp only [pairOrbit,mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl <;> simp [ha,hb]
  rw [← hs,← sum_const_nat (fun _ _ => rfl : ∀ _q ∈ (range r ×ˢ range r).filter
    (fun q => q ∈ pairOrbit p.1 p.2),value2 (τ p.1) (τ p.2) = value2 (τ p.1) (τ p.2)),sum_filter]
  refine sum_congr rfl fun q hq => ?_
  by_cases h : q ∈ pairOrbit p.1 p.2
  · rw [if_pos h]
    change _ = ∑ x ∈ pairCell τ p, ∑ y ∈ pairCell τ p, if ps y = ps x then 1 else 0
    refine sum_congr rfl fun x hx => ?_
    have hh : (∑ y ∈ pairCell τ q, if ps (liftPair r q y) = ps (liftPair r p x) then 1 else 0) =
        ∑ y ∈ pairCell τ q, if ps y = ps x then 1 else 0 := by
      refine sum_congr rfl fun y hy => ?_
      simp only [separate_two hp hq hx hy,h,true_and]
    rw [hh]
    simp only [pairOrbit,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · rfl
    · simp only [pairCell,sum_product,ps]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by split <;> split <;> omega
  · rw [if_neg h]
    refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
    exact if_neg fun he => h ((separate_two hp hq hx hy).mp he).1

theorem full_pair (r : ℕ) (τ : ℕ → Fin 3) :
    energy2 (assemble false r τ) + (∑ i ∈ range r, value2 (τ i) (τ i)) =
      2*(∑ i ∈ range r, ∑ j ∈ range r, value2 (τ i) (τ j)) := by
  rw [orbit_two,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h := sum_congr (s₁ := range r) rfl fun j _ =>
    congrArg (fun a => a * value2 (τ i) (τ j)) (pairOrbit_card i j)
  simp only [add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,sum_ite_eq,if_pos hi] at h
  rw [mul_sum]
  exact h

end PhaseRecovery.Blocks
#print axioms PhaseRecovery.Blocks.full_pair


