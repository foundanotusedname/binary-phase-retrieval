import Pilot.PhaseRecovery.TapeMask

open Finset Real
namespace PhaseRecovery.Tape
open Uniform LinearPool Encoding

/-- The output is a sorted list of masks on the sorted support. The algorithm
    obtains the support from the input, without an oracle for a realization. -/
def emit (flag : Bool) (s : Stream) : Option (List Stream × ℕ) := do
  let (qs,t,n) ← parseHead s
  let a := splitRows (coordMeter qs) t
  let b := prepare (coordKey qs) (coordMeter qs) a.1
  let D := fromTable flag b.1 b.2.1
  let out := exportRows b.1 D
  return (out,n+(a.2+(b.2.2+totalWork flag b.1 b.2.1))+out.flatten.length)

set_option maxHeartbeats 1600000 in
theorem emit_eq (qs : List ℕ) (X : Finset (Space qs)) (flag : Bool) (s : Stream)
    (h : Input qs X s) :
    let D := fromTable flag (supp X) (C X)
    let out := exportRows (supp X) D
    ∃ k, execute flag s = some ⟨qs,D,k⟩ ∧ emit flag s = some (out,k+out.flatten.length) := by
  obtain ⟨xs,hp,rfl⟩ := h
  obtain ⟨hk,he,_⟩ := prepare_spec (coord_read qs) (coord_meter qs) X xs hp
  dsimp only
  rw [execute_eq,emit,parseHead_spec]
  simp only [coordSolutions,allFromBits,splitRows_exact (coord_meter qs) _ _ xs hp,
    enumerateM,hk,he,Option.bind_eq_bind, Option.bind]
  exact ⟨_,rfl,rfl⟩

theorem input_support (qs : List ℕ) (X : Finset (Space qs)) (s : Stream) (h : Input qs X s) :
    (supp X).card ≤ s.length := by
  letI : Inhabited (Space qs) := ⟨0⟩
  obtain ⟨xs,hp,rfl⟩ := h
  rw [List.length_append,hp.flatten.length_eq]
  exact (key_count (coord_read qs) (supp X) (C X)).trans (Nat.le_add_left _ _)

theorem output_length (a : ℝ) (ha : 0 < a) :
    ∃ Q : Polynomial ℕ, ∀ (qs : List ℕ) (X : Finset (Space qs)), X.Nonempty →
      (M X:ℝ) ≤ a*(X.card:ℝ)^(5/2:ℝ)*√(Real.log X.card) → ∀ flag s, Input qs X s →
      (exportRows (supp X) (fromTable flag (supp X) (C X))).flatten.length ≤ Q.eval s.length := by
  obtain ⟨d,hd⟩ := uniform_choices a ha
  refine ⟨(Polynomial.X+Polynomial.X^2*Polynomial.X^d)*Polynomial.X,?_⟩
  intro qs X hx hm flag s hi
  obtain ⟨_,_,hl,hr⟩ := export_spec _ _ (output_subset flag X hx)
  have hc := (fromTable_16B flag X hx (C X) (fun _ _ => rfl)).2.2
  have hb := hd (Space qs) X hx hm
  have hs := input_support qs X s hi
  rw [flat_size _ _ hr,hl]
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X]
  exact Nat.mul_le_mul (hc.trans (Nat.add_le_add hs (Nat.mul_le_mul (Nat.pow_le_pow_left hs 2)
    (hb.trans (Nat.pow_le_pow_left hs d))))) hs


set_option maxHeartbeats 1200000 in
/-- The binary input specifies the full coordinate list and table. Each mask
    decodes to one normalized solution on the sorted support. -/
theorem emit_spec (a : ℝ) (ha : 0 < a) :
    ∃ P : Polynomial ℕ, ∀ (qs : List ℕ) (X : Finset (Space qs)), X.Nonempty →
    (M X:ℝ) ≤ a*(X.card:ℝ)^(5/2:ℝ)*√(Real.log X.card) → ∀ flag s, Input qs X s →
    ∃ (rs : List Stream) (k : ℕ), emit flag s = some (rs,k) ∧ rs.Nodup ∧
      (∀ r ∈ rs, r.length = (supp X).card) ∧
      rs.length = (restoreRows (supp X) rs).card ∧
      (∀ Y ∈ restoreRows (supp X) rs, C X = C Y) ∧
      (∀ Z : Finset (Space qs), C X = C Z → ∃! Y, Y ∈ restoreRows (supp X) rs ∧ related flag Z Y) ∧
      k ≤ P.eval s.length := by
  obtain ⟨P,hP⟩ := execute_spec a ha
  obtain ⟨Q,hQ⟩ := output_length a ha
  refine ⟨P+Q,?_⟩
  intro qs X hx ht flag s hi
  obtain ⟨D,k,he,hs,hc,hk⟩ := hP qs X hx ht flag s hi
  obtain ⟨j,hj,ho⟩ := emit_eq qs X flag s hi
  have eq : (D,k) = (fromTable flag (supp X) (C X),j) := by
    have hd := (Sigma.mk.inj (Option.some.inj (he.symm.trans hj))).2
    exact eq_of_heq hd
  have hD := congrArg Prod.fst eq
  have hK := congrArg Prod.snd eq
  dsimp only at hD hK
  subst D; subst k
  obtain ⟨hr,hn,hl,hw⟩ := export_spec _ _ (output_subset flag X hx)
  refine ⟨_,_,ho,hn,hw,?_,?_,?_,?_⟩
  · rw [hr];exact hl
  · rw [hr];exact hs
  · rw [hr];exact hc
  · rw [Polynomial.eval_add];exact Nat.add_le_add hk (hQ qs X hx ht flag s hi)

end PhaseRecovery.Tape
#print axioms PhaseRecovery.Tape.emit_eq
#print axioms PhaseRecovery.Tape.output_length
#print axioms PhaseRecovery.Tape.emit_spec
