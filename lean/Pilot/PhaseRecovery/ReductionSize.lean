import Pilot.PhaseRecovery.Horner
import Pilot.PhaseRecovery.EncodingTransfer

open Finset
namespace PhaseRecovery.Encoding
variable {d : ℕ}

/-- Magnitude bits and one sign bit per coordinate, plus a record delimiter. -/
def latticeLength (S : Finset (Fin d → ℤ)) :=
  1 + ∑ x ∈ S, (1 + ∑ i : Fin d, ((x i).natAbs.size+1))

def lineLength (S : Finset ℤ) := 1 + ∑ x ∈ S, (x.natAbs.size+2)

theorem grid_count (S : Finset (Fin d → ℤ)) : S.card ≤ latticeLength S := by
  have h : (∑ _x ∈ S, (1:ℕ)) ≤ ∑ x ∈ S, (1 + ∑ i : Fin d, ((x i).natAbs.size+1)) :=
    sum_le_sum fun x _ => Nat.le_add_right _ _
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h
  exact h.trans (Nat.le_add_left _ _)

theorem grid_width (S : Finset (Fin d → ℤ)) (x : Fin d → ℤ) (hx : x ∈ S) (i : Fin d) :
    (x i).natAbs.size ≤ latticeLength S := by
  let w (z : Fin d → ℤ) := 1 + ∑ j : Fin d, ((z j).natAbs.size+1)
  have hu : (x i).natAbs.size+1 ≤ ∑ j : Fin d, ((x j).natAbs.size+1) :=
    single_le_sum (f := fun j : Fin d => (x j).natAbs.size+1) (fun j _ => Nat.zero_le _) (mem_univ i)
  have hv : w x ≤ ∑ z ∈ S, w z := single_le_sum (fun _ _ => Nat.zero_le _) hx
  change _ ≤ 1 + ∑ z ∈ S, w z
  unfold w at hv ⊢
  omega

theorem radius_width (S : Finset (Fin d → ℤ)) : (radius S).natAbs.size ≤ latticeLength S := by
  have hp : 1 < 2^latticeLength S := by
    have : 1 ≤ latticeLength S := Nat.le_add_right _ _
    exact lt_of_lt_of_le (by decide : 1 < 2^1) (Nat.pow_le_pow_right (by decide) this)
  let m := S.sup fun x => univ.sup fun i => (x i).natAbs
  have hm : m ≤ 2^latticeLength S - 1 := by
    apply Finset.sup_le
    intro x hx
    apply Finset.sup_le
    intro i _
    have hw := Nat.size_le.mp (grid_width S x hx i)
    omega
  apply Nat.size_le.mpr
  change (max (1:ℤ) (m:ℤ)).natAbs < _
  omega

theorem grid_code_width (S : Finset (Fin d → ℤ)) (x : Fin d → ℤ) (hx : x ∈ S) :
    (code (radius S) x).natAbs.size ≤ d*(latticeLength S+3) := by
  exact (code_size (radius_pos S) x (box_radius S x hx)).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (radius_width S) _))

theorem encoded_length (S : Finset (Fin d → ℤ)) :
    lineLength (S.image (code (radius S))) ≤ 1+latticeLength S*(d*(latticeLength S+3)+2) := by
  unfold lineLength
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _y ∈ S.image (code (radius S)), (d*(latticeLength S+3)+2) := by
      apply sum_le_sum
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact Nat.add_le_add_right (grid_code_width S x hx) _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.cast_id]
      exact Nat.mul_le_mul_right _ (card_image_le.trans (grid_count S))

theorem encoded_charge (S : Finset (Fin d → ℤ)) :
    (∑ x ∈ S, (horner (radius S) x).2) ≤ latticeLength S * (d*(5*(d*(latticeLength S+3)+1))^2) := by
  refine (encode_table_cost S (radius_pos S) (box_radius S)).2.trans ?_
  have h := grid_count S
  have hr := radius_width S
  gcongr

theorem axis_length (i : Fin d) (S : Finset ℤ) :
    latticeLength (S.image (axis i)) ≤ 1+lineLength S*(1+d*(lineLength S+1)) := by
  have hc : S.card ≤ lineLength S := by
    have h : (∑ _x ∈ S,(1:ℕ)) ≤ ∑ x ∈ S, (x.natAbs.size+2) := sum_le_sum fun _ _ => by omega
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h
    exact h.trans (Nat.le_add_left _ _)
  unfold latticeLength
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _y ∈ S.image (axis i), (1+d*(lineLength S+1)) := by
      apply sum_le_sum
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      have hw : x.natAbs.size + 2 ≤ ∑ z ∈ S, (z.natAbs.size+2) :=
        single_le_sum (f := fun z : ℤ => z.natAbs.size+2) (fun _ _ => Nat.zero_le _) hx
      apply Nat.add_le_add_left
      calc
        _ ≤ ∑ _j : Fin d, (lineLength S+1) := by
          apply sum_le_sum
          intro j _
          by_cases e : j=i
          · subst j
            simp [axis,lineLength]
            omega
          · simp [axis,e]
        _ = _ := by simp
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.cast_id]
      exact Nat.mul_le_mul_right _ (card_image_le.trans hc)

end PhaseRecovery.Encoding
#print axioms PhaseRecovery.Encoding.encoded_length
#print axioms PhaseRecovery.Encoding.encoded_charge
#print axioms PhaseRecovery.Encoding.axis_length
