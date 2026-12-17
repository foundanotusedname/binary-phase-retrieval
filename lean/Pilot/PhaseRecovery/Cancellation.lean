import Pilot.PhaseRecovery.PermCount

open Finset
namespace PhaseRecovery.Switch

/-- Residues of the k = s² indices are exactly s-to-one. -/
theorem residue_count (s : ℕ) [NeZero s] (v : ℕ) :
    (∑ q ∈ indices s, if residue s [q] = residue s [v] then 1 else (0:ℕ)) = s := by
  have hr (q : ℕ) : residue s [q] = (q : ZMod s) := by rw [residue_map]; simp
  have h (m : ℕ) : (∑ q ∈ range (m*s), if (q : ZMod s) = (v : ZMod s) then 1 else (0:ℕ)) = m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul,sum_range_add,ih]
      have e (i : ℕ) (hi : i ∈ range s) :
          (if ((m*s+i : ℕ) : ZMod s) = (v : ZMod s) then 1 else (0:ℕ)) =
          (if i = v%s then 1 else 0) := by
        simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add]
        exact if_congr (by rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (mem_range.mp hi)]) rfl rfl
      rw [sum_congr rfl e,sum_ite_eq',if_pos (mem_range.mpr (Nat.mod_lt _ (NeZero.pos s)))]
  simp only [hr,indices,pow_two]
  exact h s

/-- Two positive labels, one negative label. Values v and q are the two negative indices. -/
def row21 (A : Finset ℕ) (v q a b : ℕ) : ℕ :=
  ∑ x ∈ A, ∑ y ∈ A, if [a,b,q].Perm [x,y,v] then 1 else (0:ℕ)

theorem row21_left (A : Finset ℕ) {v q b : ℕ} (hq : q ∈ A) (hb : b ∈ A) :
    row21 A v q v b + (if b=q then 1 else 0) = 2 := by
  have he (x y : ℕ) : [v,b,q].Perm [x,y,v] ↔ [b,q].Perm [x,y] := by
    have hp : [x,y,v].Perm [v,x,y] := List.perm_append_singleton v [x,y]
    exact ⟨fun h => (List.perm_cons _).mp (h.trans hp),
      fun h => (List.Perm.cons v h).trans hp.symm⟩
  simp only [row21,he]
  exact two_row A hb hq

theorem row21_symm (A : Finset ℕ) (v q a b : ℕ) : row21 A v q a b = row21 A v q b a := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => if_congr ?_ rfl rfl
  exact ⟨fun h => (List.Perm.swap _ _ _).trans h,fun h => (List.Perm.swap _ _ _).trans h⟩

theorem row21_miss (A : Finset ℕ) {v q a b : ℕ} (hne : q ≠ v) (ha : a ≠ v) (hb : b ≠ v) :
    row21 A v q a b = 0 := by
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => if_neg ?_
  intro he
  have hh : v ∈ [a,b,q] := he.symm.subset (by simp)
  simp [Ne.symm ha,Ne.symm hb,Ne.symm hne] at hh

theorem row21_sum (A : Finset ℕ) {v q : ℕ} (hv : v ∈ A) (hq : q ∈ A) (hne : q ≠ v) :
    (∑ a ∈ A, ∑ b ∈ A, row21 A v q a b) + 4 = 4*A.card := by
  have h (a : ℕ) (ha : a ∈ A) :
      (∑ b ∈ A, row21 A v q a b) + (if a=q then 1 else 0) + (if a=v then 3 else 0) =
      (if a=v then 2*A.card else 0) + 2 := by
    by_cases he : a=v
    · subst a
      have hs := sum_congr (s₁ := A) rfl (fun b hb => row21_left (v := v) A hq hb)
      rw [sum_add_distrib,sum_ite_eq',if_pos hq,sum_const,Nat.nsmul_eq_mul] at hs
      rw [if_neg (Ne.symm hne),if_pos rfl,if_pos rfl]
      omega
    · have ht : (∑ b ∈ A, row21 A v q a b) = row21 A v q a v :=
        sum_eq_single_of_mem v hv fun b _ hb => row21_miss A hne he hb
      rw [ht,row21_symm,row21_left A hq ha,if_neg he,if_neg he]
  have hs := sum_congr (s₁ := A) rfl h
  simp only [sum_add_distrib,sum_ite_eq',if_pos hv,if_pos hq,sum_const,Nat.nsmul_eq_mul] at hs
  omega

theorem row21_same (s v : ℕ) :
    (∑ a ∈ indices s, ∑ b ∈ indices s, row21 (indices s) v v a b) = plain s 2 0 := by
  have hp (a b x y : ℕ) : [a,b,v].Perm [x,y,v] ↔ [a,b].Perm [x,y] :=
    List.perm_append_right_iff [v] (l₁ := [a,b]) (l₂ := [x,y])
  simp only [row21,hp,plain,baseMass,sum_words_succ,words_zero,sum_singleton,List.append_nil,and_true]

def row11 (A : Finset ℕ) (v q : ℕ) :=
  ∑ a ∈ A, ∑ x ∈ A, if [a,q].Perm [x,v] then 1 else (0:ℕ)

theorem row11_val (A : Finset ℕ) {v q : ℕ} (hv : v ∈ A) (hq : q ∈ A) :
    row11 A v q = if q=v then A.card else 1 := by
  by_cases he : q=v
  · subst q
    have h (a x : ℕ) : [a,v].Perm [x,v] ↔ x=a := by
      rw [show [a,v].Perm [x,v] ↔ [a].Perm [x] from
        List.perm_append_right_iff [v] (l₁ := [a]) (l₂ := [x])]
      simp [eq_comm]
    simp only [row11,h,sum_ite_eq',if_pos rfl]
    exact (sum_congr rfl (fun a ha => if_pos ha)).trans (card_eq_sum_ones A).symm
  · have h (a x : ℕ) : [a,q].Perm [x,v] ↔ x=q ∧ v=a := by
      simp only [perm_two,Ne.symm he,and_false,false_or]
    simp only [row11,h,if_neg he]
    rw [sum_eq_single_of_mem v hv]
    · simp [hq]
    · intro a _ ha
      simp [Ne.symm ha]

end PhaseRecovery.Switch
#print axioms PhaseRecovery.Switch.row21_sum
#print axioms PhaseRecovery.Switch.residue_count

