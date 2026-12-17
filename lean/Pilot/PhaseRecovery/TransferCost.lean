import Pilot.PhaseRecovery.ReductionSize
import Pilot.PhaseRecovery.SparseReduction
import Mathlib.Algebra.Polynomial.Eval.Defs

open Finset
namespace PhaseRecovery.Encoding
variable {d : ℕ}

theorem nat_eval_mono (P : Polynomial ℕ) {m n : ℕ} (h : m ≤ n) : P.eval m ≤ P.eval n := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval_add,Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial k a => rw [Polynomial.eval_monomial,Polynomial.eval_monomial]; gcongr

theorem line_count (S : Finset ℤ) : S.card ≤ lineLength S := by
  have h : (∑ _x ∈ S,(1:ℕ)) ≤ ∑ x ∈ S, (x.natAbs.size+2) := sum_le_sum fun _ _ => by omega
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h
  exact h.trans (Nat.le_add_left _ _)

/-- One record per old key and a flat lookup for each normalized output key.
Choosing the worst-case output size S.card covers the whole decoding pass. -/
def forwardWork (S : Finset (Fin d → ℤ)) (cost : ℕ) : ℕ :=
  let L := latticeLength S
  let w := d*(L+3)+1
  (∑ x ∈ S, (horner (radius S) x).2) + S.card*d*(L+1) + 2*S.card*S.card*w + cost

def reverseWork (i : Fin d) (S : Finset ℤ) (cost : ℕ) : ℕ :=
  S.card*(d+1)*(lineLength S+1) + 2*S.card*(S.image (axis i)).card*(d+1)*(lineLength S+1) + cost

noncomputable def forwardPolynomial (d : ℕ) (P : Polynomial ℕ) :=
  let s : Polynomial ℕ := Polynomial.X
  let k : Polynomial ℕ := Polynomial.C d
  s*(k*(5*(k*(s+3)+1))^2)+s*k*(s+1)+2*s*s*(k*(s+3)+1)+P.comp (1+s*(k*(s+3)+2))

noncomputable def reversePolynomial (d : ℕ) (P : Polynomial ℕ) :=
  let s : Polynomial ℕ := Polynomial.X
  let k : Polynomial ℕ := Polynomial.C d
  s*(k+1)*(s+1)+2*s*s*(k+1)*(s+1)+P.comp (1+s*(1+k*(s+1)))

theorem forward_bound (S : Finset (Fin d → ℤ)) (P : Polynomial ℕ) (cost : ℕ)
    (h : cost ≤ P.eval (lineLength (S.image (code (radius S))))) :
    forwardWork S cost ≤ (forwardPolynomial d P).eval (latticeLength S) := by
  have he := h.trans (nat_eval_mono P (encoded_length S))
  have hc := grid_count S
  simp only [forwardWork,forwardPolynomial,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.eval_one,Polynomial.eval_ofNat]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (encoded_charge S) (by gcongr))
    (by gcongr)) he

theorem reverse_bound (i : Fin d) (S : Finset ℤ) (P : Polynomial ℕ) (cost : ℕ)
    (h : cost ≤ P.eval (latticeLength (S.image (axis i)))) :
    reverseWork i S cost ≤ (reversePolynomial d P).eval (lineLength S) := by
  have he := h.trans (nat_eval_mono P (axis_length i S))
  have hc := line_count S
  have hi : (S.image (axis i)).card ≤ lineLength S := card_image_le.trans hc
  simp only [reverseWork,reversePolynomial,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.eval_one,Polynomial.eval_ofNat]
  exact Nat.add_le_add (by gcongr) he

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]

theorem size_decode {X : Finset G} {Y : Finset H} (f : G →+ H)
    (hy : 0 ∈ Y) (hc : C (X.image f) = C Y) : Y.card ≤ (supp X).card := by
  have hs := anchored_subset hy
  rw [← same_supp hc,map_supp] at hs
  exact (card_le_card hs).trans card_image_le

/-- A promise depending only on n, E and M is preserved by translating a
realization to an anchor and pushing forward the actual sparse records. -/
theorem reduction_witness {X : Finset G} (hX : X.Nonempty) {f : G →+ H}
    (hf : Set.InjOn f (sums (supp X))) (T : G → ℕ) (ht : ∀ i ∈ supp X, T i = C X i) :
    ∃ Y : Finset H, 0 ∈ Y ∧ Y.card = X.card ∧ E Y = E X ∧ M Y = M X ∧
      supp Y = (supp X).image f ∧ C Y = rekey (supp X) T f := by
  obtain ⟨a,ha⟩ := hX
  let Z := X.image (fun x => -a+x)
  have hz : 0 ∈ Z := mem_image.mpr ⟨a,ha,neg_add_cancel _⟩
  have he : C Z = C X := C_shift X (-a)
  have hs := same_supp he
  have hi : Set.InjOn f (sums (supp Z)) := by rw [hs]; exact hf
  have hsub := anchored_subset hz
  have ht' : ∀ i ∈ supp Z, T i = C Z i := by rw [hs,he]; exact ht
  have hZ : Set.InjOn f ↑Z := fun _ h₁ _ h₂ e => map_inj hi (hsub h₁) (hsub h₂) e
  refine ⟨Z.image f,mem_image.mpr ⟨0,hz,map_zero _⟩,?_,?_,?_,?_,?_⟩
  · rw [card_image_of_injOn hZ,same_size he]
  · rw [map_E hi hsub,E_congr he]
  · rw [map_M hi hsub,M_congr he]
  · rw [map_supp,hs]
  · exact (rekey_table hz T ht' hi).symm.trans (by rw [hs])

end PhaseRecovery.Encoding
#print axioms PhaseRecovery.Encoding.forward_bound
#print axioms PhaseRecovery.Encoding.reverse_bound
#print axioms PhaseRecovery.Encoding.reduction_witness
