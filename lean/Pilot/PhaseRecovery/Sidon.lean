import Pilot.PhaseRecovery.IntegerLabels
import Pilot.PhaseRecovery.DirectCancel

open Finset
namespace PhaseRecovery.Direct

private theorem perm_pair {a b c d : ℤ} (h : [a,b].Perm [c,d]) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have hm := h.mem_iff.mp (show a ∈ [a,b] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h1|h2
  · subst c
    exact Or.inl ⟨rfl,by simpa using h.cons_inv⟩
  · subst d
    have hh : [a,b].Perm [a,c] := h.trans (List.Perm.swap _ _ _)
    exact Or.inr ⟨rfl,by simpa using hh.cons_inv⟩

theorem orbit_of_perm {a b c d e f : ℤ} (h : [a,b,c].Perm [d,e,f]) :
    (d,e,f) ∈ orbit3 (a,b,c) := by
  have hm := h.mem_iff.mp (show a ∈ [a,b,c] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h1|h2|h3
  · subst d
    rcases perm_pair h.cons_inv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [orbit3]
  · subst e
    have hh : [a,b,c].Perm [a,d,f] := h.trans (List.Perm.swap _ _ _)
    rcases perm_pair hh.cons_inv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [orbit3]
  · subst f
    have hh : [a,b,c].Perm [a,d,e] := (h.trans (List.Perm.cons d (List.Perm.swap _ _ _))).trans (List.Perm.swap _ _ _)
    rcases perm_pair hh.cons_inv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [orbit3]

def scaled (r : ℕ) (q : ℤ) := (labels r).image (fun x => q*x)

theorem scaled_size (r : ℕ) {q : ℤ} (hq : 0 < q) : (scaled r q).card = r := by
  rw [scaled,card_image_of_injective _ (show Function.Injective (fun x : ℤ => q*x) from
    fun _ _ he => mul_left_cancel₀ hq.ne' he),labels_size]

theorem scaled_dvd (r : ℕ) (q : ℤ) (x : ℤ) (hx : x ∈ scaled r q) : q ∣ x := by
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  exact dvd_mul_right _ _

theorem scaled_zero (r : ℕ) {q : ℤ} (hq : 0 < q) : M (scaled r q) = 0 := by
  by_contra hn
  obtain ⟨⟨⟨a,b,c⟩,d,e,f⟩,h⟩ := card_pos.mp (Nat.pos_of_ne_zero hn : 0 < (collisions (scaled r q)).card)
  simp only [collisions,mem_filter,triples,mem_product,ts] at h
  obtain ⟨⟨⟨ha,hb,hc⟩,hd,he,hf⟩,hs,hne⟩ := h
  have rep (x : ℤ) (hx : x ∈ scaled r q) : ∃ i < r, x=q*(mark r i:ℤ) := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact ⟨i,mem_range.mp hi,rfl⟩
  obtain ⟨i,hi,rfl⟩ := rep a ha
  obtain ⟨j,hj,rfl⟩ := rep b hb
  obtain ⟨k,hk,rfl⟩ := rep c hc
  obtain ⟨l,hl,rfl⟩ := rep d hd
  obtain ⟨u,hu,rfl⟩ := rep e he
  obtain ⟨v,hv,rfl⟩ := rep f hf
  simp only [← mul_add] at hs
  have heq := mul_left_cancel₀ hq.ne' hs
  have hp := mark_perm r i j k l u v hi hj hk hl hu hv (by exact_mod_cast heq)
  apply hne
  apply orbit_of_perm
  simpa only [List.map_cons,List.map_nil] using (hp.map (fun t => q*(mark r t:ℤ)))

theorem nonsym_of_zero {A : Finset ℤ} (ha : 3 ≤ A.card) (hm : M A = 0) : ¬ Sym A := by
  rintro ⟨t,ht⟩
  obtain ⟨a,h₁⟩ := card_pos.mp (by omega : 0 < A.card)
  have hn : ¬ A ⊆ ({a,t-a} : Finset ℤ) := by
    intro h
    have hc := (card_le_card h).trans (card_insert_le _ _)
    rw [card_singleton] at hc
    omega
  obtain ⟨b,hb,hab⟩ := not_subset.mp hn
  simp only [mem_insert,mem_singleton,not_or] at hab
  have he : 0 < E A := by
    rw [← pairCollisions_eq_E]
    apply card_pos.mpr
    refine ⟨((a,t-a),(b,t-b)),?_⟩
    simp only [pairCollisions,mem_filter,mem_product,pairOrbit,mem_insert,mem_singleton,Prod.mk.injEq]
    exact ⟨⟨⟨h₁,ht _ h₁⟩,hb,ht _ hb⟩,by omega,fun h => h.elim (fun e => hab.1 e.1) (fun e => hab.2 e.1)⟩
  have hp := (Nat.mul_pos (by omega : 0 < A.card) he).trans_le (nE_le_M A)
  omega

end PhaseRecovery.Direct
#print axioms PhaseRecovery.Direct.scaled_zero
#print axioms PhaseRecovery.Direct.nonsym_of_zero


