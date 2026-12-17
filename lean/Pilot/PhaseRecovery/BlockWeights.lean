import Pilot.PhaseRecovery.BlockSlice

open Finset
namespace PhaseRecovery.Blocks

private theorem orbit_sizes (a b c : ℕ) :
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

def cellValue (a b c : Fin 3) : ℕ :=
  let S := low false a ×ˢ low false b ×ˢ low false c
  ∑ x ∈ S, ∑ y ∈ S, if ts x = ts y then 1 else 0

theorem count_value (τ : ℕ → Fin 3) (a b c : ℕ) :
    lowCount τ (a,b,c) (a,b,c) = cellValue (τ a) (τ b) (τ c) := rfl

theorem weighted_point (F : ℕ → ℕ → ℕ → ℕ) (a b c : ℕ) :
    (orbit3 (a,b,c)).card * F a b c + (if a=b then 3*F a a c else 0) +
       (if a=c then 3*F a b a else 0) + (if b=c then 3*F a b b else 0) =
      6*F a b c + if a=b then (if a=c then 4*F a a a else 0) else 0 := by
  have h := congrArg (fun n => n*F a b c) (orbit_sizes a b c)
  simp only [add_mul,ite_mul,zero_mul] at h
  by_cases hab : a=b
  · subst b
    by_cases hac : a=c
    · subst c; simp only [if_true] at h ⊢; omega
    · simp only [if_true,if_neg hac] at h ⊢; omega
  by_cases hac : a=c
  · subst c; simp only [if_true,if_neg hab,if_neg (Ne.symm hab)] at h ⊢; omega
  by_cases hbc : b=c
  · subst c; simp only [if_true,if_neg hab] at h ⊢; omega
  simp only [if_neg hab,if_neg hac,if_neg hbc] at h ⊢
  omega

theorem weighted_rows (S : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ) (a : ℕ) (ha : a ∈ S) :
    (∑ b ∈ S, ∑ c ∈ S, (orbit3 (a,b,c)).card*F a b c) +
      3*(∑ c ∈ S, F a a c) + 3*(∑ b ∈ S, F a b a) + 3*(∑ b ∈ S, F a b b) =
      6*(∑ b ∈ S, ∑ c ∈ S, F a b c) + 4*F a a a := by
  have h := sum_congr (s₁ := S) rfl fun b hb =>
    sum_congr (s₁ := S) rfl fun c _ => weighted_point F a b c

  simp only [sum_add_distrib,sum_ite_irrel,sum_const_zero, sum_ite_eq, if_pos ha] at h
  simp only [mul_sum]
  simpa [sum_ite_irrel,ha,mul_sum] using h

theorem weighted_total (S : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ) :
    (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, (orbit3 (a,b,c)).card*F a b c) +
      3*(∑ a ∈ S, ∑ c ∈ S, F a a c) + 3*(∑ a ∈ S, ∑ b ∈ S, F a b a) +
      3*(∑ a ∈ S, ∑ b ∈ S, F a b b) =
      6*(∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, F a b c) + 4*∑ a ∈ S, F a a a := by
  simpa only [sum_add_distrib,mul_sum] using
    (sum_congr (s₁ := S) rfl fun a ha => weighted_rows S F a ha)

theorem full_count (r : ℕ) (τ : ℕ → Fin 3) :
    tripleEnergy (assemble false r τ) +
      3*(∑ a ∈ range r, ∑ c ∈ range r, cellValue (τ a) (τ a) (τ c)) +
      3*(∑ a ∈ range r, ∑ b ∈ range r, cellValue (τ a) (τ b) (τ a)) +
      3*(∑ a ∈ range r, ∑ b ∈ range r, cellValue (τ a) (τ b) (τ b)) =
      6*(∑ a ∈ range r, ∑ b ∈ range r, ∑ c ∈ range r, cellValue (τ a) (τ b) (τ c)) +
      4*∑ a ∈ range r, cellValue (τ a) (τ a) (τ a) := by
  rw [orbit_formula]
  simp only [triples,sum_product,count_value]
  exact weighted_total _ (fun a b c => cellValue (τ a) (τ b) (τ c))

end PhaseRecovery.Blocks
#print axioms PhaseRecovery.Blocks.full_count

