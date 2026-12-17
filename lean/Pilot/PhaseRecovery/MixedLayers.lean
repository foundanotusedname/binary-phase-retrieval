import Pilot.PhaseRecovery.Cancellation

open Finset
namespace PhaseRecovery.Switch

/-- Sum the diagonal case and a constant off-diagonal case within each residue. -/
theorem sum_diag (A : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R]
    (r d e : ℕ) (g : ℕ → ℕ → ℕ) (hr : ∀ v ∈ A, R v v)
    (hm : ∀ v ∈ A, (∑ q ∈ A, if R v q then 1 else (0:ℕ)) = r)
    (hd : ∀ v ∈ A, g v v = d) (he : ∀ v ∈ A, ∀ q ∈ A, q ≠ v → g v q = e) :
    (∑ v ∈ A, ∑ q ∈ A, if R v q then g v q else 0) = A.card * (d + (r-1)*e) := by
  rw [← Nat.nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun v hv => ?_
  let B := A.filter (R v)
  have hb : v ∈ B := mem_filter.mpr ⟨hv,hr v hv⟩
  have hc : B.card = r := by rw [show B = A.filter (R v) from rfl,card_filter]; exact hm v hv
  rw [← sum_filter,← add_sum_erase _ _ hb,hd v hv]
  have ht : (∑ q ∈ B.erase v, g v q) = ∑ _q ∈ B.erase v, e := by
    refine sum_congr rfl fun q hq => he v hv q ?_ (mem_erase.mp hq).1
    exact (mem_filter.mp (mem_erase.mp hq).2).1
  rw [ht,sum_const,Nat.nsmul_eq_mul,card_erase_of_mem hb,hc]

variable (s : ℕ)

theorem group_single_neg (p : ℕ) (R : List ℕ → List ℕ → Prop) [DecidableRel R] :
    baseMass s p 1 R = ∑ v ∈ indices s, ∑ q ∈ indices s,
      if R [q] [v] then (∑ u ∈ words (indices s) p, ∑ a ∈ words (indices s) p,
        if (u ++ [q]).Perm (a ++ [v]) then 1 else (0:ℕ)) else 0 := by
  unfold baseMass
  simp only [sum_words_succ,words_zero,sum_singleton]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : R [q] [v] <;> simp only [h,and_true,and_false,if_true,if_false,sum_const_zero]

theorem indices_card : (indices s).card = s^2 := by simp [indices]

theorem mass11 (R : List ℕ → List ℕ → Prop) [DecidableRel R] (r : ℕ)
    (hr : ∀ v ∈ indices s, R [v] [v])
    (hm : ∀ v ∈ indices s, (∑ q ∈ indices s, if R [q] [v] then 1 else (0:ℕ)) = r) :
    baseMass s 1 1 R = s^2*(s^2+(r-1)) := by
  rw [group_single_neg]
  simp only [sum_words_succ,words_zero,sum_singleton,List.cons_append,List.nil_append]
  have h := sum_diag (indices s) (fun v q => R [q] [v]) r (s^2) 1 (row11 (indices s)) hr hm
    (fun v hv => by rw [row11_val _ hv hv,if_pos rfl,indices_card])
    (fun v hv q hq he => by rw [row11_val _ hv hq,if_neg he])
  rw [indices_card,mul_one] at h
  exact h

theorem plain11 : plain s 1 1 = s^2*(s^2+(s^2-1)) := by
  apply mass11 s _ _ (fun _ _ => trivial)
  intro v _
  simp only [if_true,← card_eq_sum_ones,indices_card]

variable [NeZero s]

theorem fixed11 : fixed s 1 1 = s^2*(s^2+(s-1)) :=
  mass11 s _ _ (fun _ _ => rfl) (fun v _ => residue_count s v)

theorem fixed21 : fixed s 2 1 = s^2*(plain s 2 0 + (s-1)*(4*s^2-4)) := by
  unfold fixed
  rw [group_single_neg]
  simp only [sum_words_succ,words_zero,sum_singleton,List.cons_append,List.nil_append]
  have h := sum_diag (indices s) (fun v q => residue s [q] = residue s [v]) s
    (plain s 2 0) (4*s^2-4)
    (fun v q => ∑ a ∈ indices s, ∑ b ∈ indices s, row21 (indices s) v q a b)
    (fun _ _ => rfl) (fun v _ => residue_count s v) (fun v _ => row21_same s v)
    (fun v hv q hq hne => by
      have he := row21_sum (indices s) hv hq hne
      rw [indices_card] at he
      rw [← he,Nat.add_sub_cancel])
  rw [indices_card] at h
  exact h

end PhaseRecovery.Switch
#print axioms PhaseRecovery.Switch.fixed21
#print axioms PhaseRecovery.Switch.fixed11
#print axioms PhaseRecovery.Switch.plain11

