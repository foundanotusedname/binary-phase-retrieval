import Pilot.PhaseRecovery.LowValues

open Finset
namespace PhaseRecovery.Blocks

def weighted (p k : ℕ) (f : Fin 3 → ℕ) := p*k*f 0 + 2*k*f 1 + k*f 2

theorem sum_kind (p k : ℕ) (f : Fin 3 → ℕ) :
    ∑ i ∈ range (total p k), f (kind p k i) = weighted p k f := kind_sum p k f

theorem raw_triple (p k : ℕ) :
    tripleEnergy (exampleSet false p k) +
      3*weighted p k (fun a => weighted p k (fun b => cellValue a a b)) +
      3*weighted p k (fun a => weighted p k (fun b => cellValue a b a)) +
      3*weighted p k (fun a => weighted p k (fun b => cellValue a b b)) =
      6*weighted p k (fun a => weighted p k (fun b => weighted p k (fun c => cellValue a b c))) +
      4*weighted p k (fun a => cellValue a a a) := by
  have h := full_count (total p k) (kind p k)
  have aux (f : Fin 3 → Fin 3 → ℕ) :
      (∑ a ∈ range (total p k), ∑ b ∈ range (total p k), f (kind p k a) (kind p k b)) =
      weighted p k (fun a => weighted p k (fun b => f a b)) := by
    rw [← sum_kind]
    exact sum_congr rfl fun i _ => sum_kind p k (f (kind p k i))
  have aux3 (f : Fin 3 → Fin 3 → Fin 3 → ℕ) :
      (∑ a ∈ range (total p k), ∑ b ∈ range (total p k), ∑ c ∈ range (total p k),
        f (kind p k a) (kind p k b) (kind p k c)) =
      weighted p k (fun a => weighted p k (fun b => weighted p k (fun c => f a b c))) := by
    rw [← sum_kind]
    exact sum_congr rfl fun i _ => aux (f (kind p k i))
  rw [aux (fun a b => cellValue a a b),aux (fun a b => cellValue a b a),
    aux (fun a b => cellValue a b b),aux3 cellValue,sum_kind p k (fun a => cellValue a a a)] at h
  exact h

theorem M_50 (k : ℕ) (hk : 1 ≤ k) :
    M (exampleSet false 12 k) + 252954*k^2 = 1621476*k^3 + 11208*k := by
  have h := raw_triple 12 k
  simp only [weighted,value_000, value_001, value_002, value_010, value_011, value_012, value_020, value_021, value_022, value_100, value_101, value_102, value_110, value_111, value_112, value_120, value_121, value_122, value_200, value_201, value_202, value_210, value_211, value_212, value_220, value_221, value_222] at h
  have hc := (examples 12 k (by decide) hk).2.2.1 false
  have he := M_table (exampleSet false 12 k)
  rw [← tripleEnergy_table,hc] at he
  linarith only [h,he]

theorem M_47 (k : ℕ) (hk : 1 ≤ k) :
    M (exampleSet false 11 k) + 226890*k^2 = 1346544*k^3 + 10848*k := by
  have h := raw_triple 11 k
  simp only [weighted,value_000, value_001, value_002, value_010, value_011, value_012, value_020, value_021, value_022, value_100, value_101, value_102, value_110, value_111, value_112, value_120, value_121, value_122, value_200, value_201, value_202, value_210, value_211, value_212, value_220, value_221, value_222] at h
  have hc := (examples 11 k (by decide) hk).2.2.1 false
  have he := M_table (exampleSet false 11 k)
  rw [← tripleEnergy_table,hc] at he
  linarith only [h,he]

end PhaseRecovery.Blocks
#print axioms PhaseRecovery.Blocks.M_50
#print axioms PhaseRecovery.Blocks.M_47
