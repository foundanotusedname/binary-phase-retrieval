import Pilot.PhaseRecovery.TapePrint

open Finset Real
namespace PhaseRecovery.Tape
open Uniform LinearPool Encoding

variable {G : Type} [LinearOrder G] {put : G → Stream} {get : Reader G}

/-- The traversal of a finite family may be chosen arbitrarily. -/
noncomputable def sendRows (put : G → Stream) (S : Finset G) (D : Finset (Finset G)) :=
  writeRows put S D.toList

theorem sendRows_spec [Inhabited G] (h : Parses put get) (S : Finset G) (T : G → ℕ)
    (D : Finset (Finset G)) (hy : ∀ Y ∈ D, Y ⊆ S) :
    (sendRows put S D).1 = exportRows S D ∧
    (sendRows put S D).2 ≤ outputCost S.card (tape put S T).length D.card := by
  have ht := writeRows_spec h S T D.toList (Finset.nodup_toList _)
    (fun Y hY => hy Y (Finset.mem_toList.mp hY))
  rw [Finset.toList_toFinset,Finset.length_toList] at ht
  exact ht

noncomputable def bill (d : ℕ) : Polynomial ℕ :=
  let x := (Polynomial.X : Polynomial ℕ)
  let n := x+x^2*x^d
  n*(x*(x+2)) + n*(2*(n*x)+n+1) + n*x

theorem bill_bound {w L n t d : ℕ} (hw : w ≤ t) (hl : L ≤ t) (hn : n ≤ t+t^2*t^d) :
    outputCost w L n ≤ (bill d).eval t := by
  simp only [bill,outputCost,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_mul,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat]
  gcongr

theorem writer_bound (a : ℝ) (ha : 0 < a) :
    ∃ Q : Polynomial ℕ, ∀ (qs : List ℕ) (X : Finset (Space qs)), X.Nonempty →
      (M X:ℝ) ≤ a*(X.card:ℝ)^(5/2:ℝ)*√(Real.log X.card) → ∀ flag s, Input qs X s →
      let r := sendRows (coordKey qs) (supp X) (fromTable flag (supp X) (C X))
      r.1 = exportRows (supp X) (fromTable flag (supp X) (C X)) ∧ r.2 ≤ Q.eval s.length := by
  obtain ⟨d,hd⟩ := uniform_choices a ha
  refine ⟨bill d,?_⟩
  intro qs X hx hm flag s hi
  letI : Inhabited (Space qs) := ⟨0⟩
  obtain ⟨hr,hb⟩ := sendRows_spec (coord_read qs) (supp X) (C X) _ (output_subset flag X hx)
  have hc := (fromTable_16B flag X hx (C X) (fun _ _ => rfl)).2.2
  have hs := input_support qs X s hi
  have hl : (tape (coordKey qs) (supp X) (C X)).length ≤ s.length := by
    obtain ⟨xs,hp,rfl⟩ := hi
    rw [List.length_append,hp.flatten.length_eq]
    exact Nat.le_add_left _ _
  exact ⟨hr,hb.trans (bill_bound hs hl (hc.trans (Nat.add_le_add hs (Nat.mul_le_mul
    (Nat.pow_le_pow_left hs 2) ((hd (Space qs) X hx hm).trans (Nat.pow_le_pow_left hs d))))))⟩

noncomputable def writer (flag : Bool) (s : Stream) : Option (List Stream × ℕ) := do
  let (qs,t,n) ← parseHead s
  let a := splitRows (coordMeter qs) t
  let b := prepare (coordKey qs) (coordMeter qs) a.1
  let D := fromTable flag b.1 b.2.1
  let out := sendRows (coordKey qs) b.1 D
  return (out.1,n+(a.2+(b.2.2+totalWork flag b.1 b.2.1))+out.2)

set_option maxHeartbeats 1600000 in
theorem writer_eq (qs : List ℕ) (X : Finset (Space qs)) (flag : Bool) (s : Stream)
    (h : Input qs X s) :
    let D := fromTable flag (supp X) (C X)
    let out := sendRows (coordKey qs) (supp X) D
    ∃ k, execute flag s = some ⟨qs,D,k⟩ ∧ writer flag s = some (out.1,k+out.2) := by
  obtain ⟨xs,hp,rfl⟩ := h
  obtain ⟨hk,he,_⟩ := prepare_spec (coord_read qs) (coord_meter qs) X xs hp
  dsimp only
  rw [execute_eq,writer,parseHead_spec]
  simp only [coordSolutions,allFromBits,splitRows_exact (coord_meter qs) _ _ xs hp,
    enumerateM,hk,he,Option.bind_eq_bind, Option.bind]
  exact ⟨_,rfl,rfl⟩

set_option maxHeartbeats 1200000 in
/-- The binary input specifies the full coordinate list and table. Each mask
    decodes to one normalized solution on the sorted support. -/
theorem writer_spec (a : ℝ) (ha : 0 < a) :
    ∃ P : Polynomial ℕ, ∀ (qs : List ℕ) (X : Finset (Space qs)), X.Nonempty →
    (M X:ℝ) ≤ a*(X.card:ℝ)^(5/2:ℝ)*√(Real.log X.card) → ∀ flag s, Input qs X s →
    ∃ (rs : List Stream) (k : ℕ), writer flag s = some (rs,k) ∧ rs.Nodup ∧
      (∀ r ∈ rs, r.length = (supp X).card) ∧
      rs.length = (restoreRows (supp X) rs).card ∧
      (∀ Y ∈ restoreRows (supp X) rs, C X = C Y) ∧
      (∀ Z : Finset (Space qs), C X = C Z → ∃! Y, Y ∈ restoreRows (supp X) rs ∧ related flag Z Y) ∧
      k ≤ P.eval s.length := by
  obtain ⟨P,hP⟩ := execute_spec a ha
  obtain ⟨Q,hQ⟩ := writer_bound a ha
  refine ⟨P+Q,?_⟩
  intro qs X hx ht flag s hi
  obtain ⟨D,k,he,hs,hc,hk⟩ := hP qs X hx ht flag s hi
  obtain ⟨j,hj,ho⟩ := writer_eq qs X flag s hi
  have eq : (D,k) = (fromTable flag (supp X) (C X),j) := by
    have hd := (Sigma.mk.inj (Option.some.inj (he.symm.trans hj))).2
    exact eq_of_heq hd
  have hD := congrArg Prod.fst eq
  have hK := congrArg Prod.snd eq
  dsimp only at hD hK
  subst D; subst k
  obtain ⟨hr,hn,hl,hw⟩ := export_spec _ _ (output_subset flag X hx)
  obtain ⟨heq,hcost⟩ := hQ qs X hx ht flag s hi
  rw [heq] at ho
  refine ⟨_,_,ho,hn,hw,?_,?_,?_,?_⟩
  · rw [hr];exact hl
  · rw [hr];exact hs
  · rw [hr];exact hc
  · rw [Polynomial.eval_add];exact Nat.add_le_add hk hcost

end PhaseRecovery.Tape
#print axioms PhaseRecovery.Tape.sendRows_spec
#print axioms PhaseRecovery.Tape.writer_bound
#print axioms PhaseRecovery.Tape.writer_spec
