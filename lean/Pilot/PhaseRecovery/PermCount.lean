import Pilot.PhaseRecovery.FiberCount

open Finset
namespace PhaseRecovery.Switch

theorem perm_two (a b x y : ℕ) : [a,b].Perm [x,y] ↔ (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
  constructor
  · intro h
    have hx := h.symm.subset (List.mem_cons_self ..)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact .inl ⟨rfl,by simpa using ((List.perm_cons _).mp h).symm⟩
    · have e := (List.perm_cons _).mp ((List.Perm.swap _ _ []).trans h)
      exact .inr ⟨rfl,by simpa using e.symm⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact List.Perm.refl _
    · exact List.Perm.swap _ _ _

theorem perm_three (a b c x y z : ℕ) : [a,b,c].Perm [x,y,z] ↔ (x,y,z) ∈ orbit3 (a,b,c) := by
  constructor
  · intro h
    have hx := h.symm.subset (List.mem_cons_self ..)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    simp only [orbit3,mem_insert,mem_singleton,Prod.mk.injEq]
    rcases hx with rfl|rfl|rfl
    · exact (perm_two _ _ _ _).mp ((List.perm_cons _).mp h) |>.elim
        (fun e => .inl ⟨rfl,e⟩) (fun e => .inr (.inl ⟨rfl,e⟩))
    · have e := (perm_two _ _ _ _).mp ((List.perm_cons _).mp ((List.Perm.swap _ _ [_]).trans h))
      exact .inr (.inr (e.elim (fun he => .inl ⟨rfl,he⟩) (fun he => .inr (.inl ⟨rfl,he⟩))))
    · have e := (perm_two _ _ _ _).mp ((List.perm_cons _).mp
        ((List.perm_append_singleton _ [_,_]).symm.trans h))
      exact .inr (.inr (.inr (.inr (e.elim (fun he => .inl ⟨rfl,he⟩) (fun he => .inr ⟨rfl,he⟩)))))
  · simp only [orbit3,mem_insert,mem_singleton,Prod.mk.injEq]
    rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    · exact List.Perm.refl _
    · exact List.Perm.cons _ (List.Perm.swap _ _ _)
    · exact List.Perm.swap _ _ _
    · exact (List.perm_append_singleton _ [_,_]).symm
    · exact List.perm_append_singleton _ [_,_]
    · exact (List.perm_append_singleton _ [_,_]).trans (List.Perm.cons _ (List.Perm.swap _ _ _))

theorem two_row (A : Finset ℕ) {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) :
    (∑ x ∈ A, ∑ y ∈ A, if [a,b].Perm [x,y] then 1 else (0:ℕ)) + (if a=b then 1 else 0) = 2 := by
  have he : ((A ×ˢ A).filter fun t => [a,b].Perm [t.1,t.2]) = {(a,b),(b,a)} := by
    ext ⟨x,y⟩
    simp only [mem_filter,mem_product,perm_two,mem_insert,mem_singleton,Prod.mk.injEq]
    exact ⟨And.right,fun h => ⟨by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨by assumption,by assumption⟩,h⟩⟩
  have he := congrArg Finset.card he
  rw [card_filter,sum_product] at he
  rw [he]
  by_cases h : a=b
  · simp [h]
  · simp [h]

theorem three_row (A : Finset ℕ) {a b c : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) :
    (∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, if [a,b,c].Perm [x,y,z] then 1 else (0:ℕ)) =
    (orbit3 (a,b,c)).card := by
  have he : ((triples A).filter fun t => [a,b,c].Perm [t.1,t.2.1,t.2.2]) = orbit3 (a,b,c) := by
    ext ⟨x,y,z⟩
    rw [mem_filter,perm_three]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    simp only [orbit3,mem_insert,mem_singleton,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      simp only [triples,mem_product] <;> exact ⟨by assumption,by assumption,by assumption⟩
  have h := congrArg Finset.card he
  rw [card_filter] at h
  simpa only [triples,sum_product] using h

theorem words_zero (A : Finset ℕ) : words A 0 = {[]} := rfl

variable (s : ℕ)

theorem plain_zero : plain s 0 0 = 1 := by
  simp only [plain,baseMass,words_zero,sum_singleton,and_true,List.append_nil]
  exact if_pos (List.Perm.refl _)

theorem plain_one : plain s 1 0 = s^2 := by
  simp only [plain,baseMass,sum_words_succ,words_zero, sum_singleton, List.append_nil,and_true]
  have h (x : ℕ) (hx : x ∈ indices s) : (∑ y ∈ indices s, if [x].Perm [y] then 1 else (0:ℕ)) = 1 := by
    have he (y : ℕ) : [x].Perm [y] ↔ x = y := by simp
    simp only [he]
    simp [hx]
  rw [sum_congr rfl h,← card_eq_sum_ones,indices,card_range]

theorem plain_two : plain s 2 0 + s^2 = 2*(s^2)^2 := by
  have h (a : ℕ) (ha : a ∈ indices s) := sum_congr (s₁ := indices s) rfl (fun _ hb => two_row _ ha hb)
  have hh := sum_congr (s₁ := indices s) rfl h
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at hh
  have hdiag (a : ℕ) (ha : a ∈ indices s) : (∑ b ∈ indices s, if a=b then 1 else (0:ℕ)) = 1 := by
    rw [sum_ite_eq,if_pos ha]
  have hd := sum_congr (s₁ := indices s) rfl hdiag
  rw [hd,sum_const,Nat.nsmul_eq_mul,mul_one] at hh
  rw [show (indices s).card = s^2 by simp [indices]] at hh
  simp only [plain,baseMass,sum_words_succ,words_zero,sum_singleton,List.append_nil,and_true]
  exact hh.trans (by ring)

theorem plain_three : plain s 3 0 + 9*(s^2)^2 = 6*(s^2)^3+4*(s^2) := by
  have h := permutation_count (indices s)
  simp only [triples,sum_product,show (indices s).card = s^2 by simp [indices]] at h
  simp only [plain,baseMass,sum_words_succ,words_zero,sum_singleton,List.append_nil,and_true]
  refine Eq.trans ?_ h
  exact congrArg (· + 9*(s^2)^2) (sum_congr rfl fun _ ha => sum_congr rfl fun _ hb =>
    sum_congr rfl fun _ hc => three_row _ ha hb hc)

end PhaseRecovery.Switch


