import Pilot.PhaseRecovery.TapeJoint

open Finset Real
namespace PhaseRecovery.Tape
open Uniform LinearPool Encoding

variable {G : Type} [LinearOrder G] {put : G → Stream} {get : Reader G}

/-- Every traversal of the multiset gives the same result after sorting masks. -/
theorem sortedMasks_perm (xs ys : List Stream) (hp : xs.Perm ys) :
    (orderRows xs).1 = (orderRows ys).1 :=
  List.eq_of_perm_of_sorted ((orderRows_perm xs).trans (hp.trans (orderRows_perm ys).symm))
    (orderRows_sorted xs) (orderRows_sorted ys)

def orderedMasks (m : Multiset Stream) : List Stream :=
  Quot.lift (fun xs => (orderRows xs).1) sortedMasks_perm m

def computedMark (put : G → Stream) (S Y : Finset G) :=
  (writeMark put (Y.sort (· ≤ ·)) (S.sort (· ≤ ·))).1

def canonicalRows (put : G → Stream) (S : Finset G) (D : Finset (Finset G)) (L : ℕ) :=
  (orderedMasks (D.val.map (computedMark put S)),outputCost S.card L D.card)

theorem realizedRows (put : G → Stream) (S : Finset G) (D : Finset (Finset G))
    (ys : List (Finset G)) (h : (ys : Multiset (Finset G)) = D.val) (L : ℕ) :
    (canonicalRows put S D L).1 = (writeRows put S ys).1 := by
  have e : (makeRows put S ys).1 = ys.map (computedMark put S) := by
    clear h
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [makeRows,List.map_cons];exact congrArg (List.cons _) ih
  dsimp only [canonicalRows,writeRows]
  rw [← h,e]
  rfl

theorem canonicalRows_spec [Inhabited G] (h : Parses put get) (S : Finset G) (T : G → ℕ)
    (D : Finset (Finset G)) (hy : ∀ Y ∈ D, Y ⊆ S) (L : ℕ) (hl : (tape put S T).length ≤ L) :
    (canonicalRows put S D L).1 = exportRows S D ∧
    ∀ ys : List (Finset G), (ys : Multiset (Finset G)) = D.val →
      (writeRows put S ys).1 = (canonicalRows put S D L).1 ∧
      (writeRows put S ys).2 ≤ (canonicalRows put S D L).2 := by
  have row (ys : List (Finset G)) (he : (ys : Multiset (Finset G)) = D.val) :
      (writeRows put S ys).1 = exportRows S D ∧
      (writeRows put S ys).2 ≤ (canonicalRows put S D L).2 := by
    have hn : ys.Nodup := by
      change (ys : Multiset (Finset G)).Nodup
      rw [he];exact D.nodup
    have hd : ys.toFinset = D := by
      ext Y
      rw [List.mem_toFinset]
      change Y ∈ (ys : Multiset (Finset G)) ↔ Y ∈ D.val
      rw [he]
    obtain ⟨ha,hb⟩ := writeRows_spec h S T ys hn (fun Y hY => hy Y (by rw [← hd];exact List.mem_toFinset.mpr hY))
    have hc : ys.length = D.card := by rw [← hd,List.toFinset_card_of_nodup hn]
    rw [hd] at ha
    rw [hc] at hb
    refine ⟨ha,hb.trans ?_⟩
    dsimp only [canonicalRows,outputCost]
    gcongr
  constructor
  · have ht : (D.toList : Multiset (Finset G)) = D.val := Finset.coe_toList D
    exact (realizedRows put S D D.toList ht L).trans (row _ ht).1
  · intro ys he
    exact ⟨(realizedRows put S D ys he L).symm,(row ys he).2⟩

theorem canonicalWriter_bound (a : ℝ) (ha : 0 < a) :
    ∃ Q : Polynomial ℕ, ∀ (qs : List ℕ) (X : Finset (Space qs)), X.Nonempty →
      (M X:ℝ) ≤ a*(X.card:ℝ)^(5/2:ℝ)*√(Real.log X.card) → ∀ flag s, Input qs X s →
      let r := canonicalRows (coordKey qs) (supp X) (fromTable flag (supp X) (C X)) s.length
      r.1 = exportRows (supp X) (fromTable flag (supp X) (C X)) ∧ r.2 ≤ Q.eval s.length := by
  obtain ⟨d,hd⟩ := uniform_choices a ha
  refine ⟨bill d,?_⟩
  intro qs X hx hm flag s hi
  letI : Inhabited (Space qs) := ⟨0⟩
  have hc := (fromTable_16B flag X hx (C X) (fun _ _ => rfl)).2.2
  have hs := input_support qs X s hi
  have hl : (tape (coordKey qs) (supp X) (C X)).length ≤ s.length := by
    obtain ⟨xs,hp,rfl⟩ := hi
    rw [List.length_append,hp.flatten.length_eq]
    exact Nat.le_add_left _ _
  have hr := (canonicalRows_spec (coord_read qs) (supp X) (C X) _ (output_subset flag X hx) s.length hl).1
  exact ⟨hr,bill_bound hs le_rfl (hc.trans (Nat.add_le_add hs (Nat.mul_le_mul
    (Nat.pow_le_pow_left hs 2) ((hd (Space qs) X hx hm).trans (Nat.pow_le_pow_left hs d)))))⟩

def canonicalWriter (flag : Bool) (s : Stream) : Option (List Stream × ℕ) := do
  let (qs,t,n) ← parseHead s
  let a := splitRows (coordMeter qs) t
  let b := prepare (coordKey qs) (coordMeter qs) a.1
  let D := fromTable flag b.1 b.2.1
  let out := canonicalRows (coordKey qs) b.1 D s.length
  return (out.1,n+(a.2+(b.2.2+totalWork flag b.1 b.2.1))+out.2)

set_option maxHeartbeats 1600000 in
theorem canonicalWriter_eq (qs : List ℕ) (X : Finset (Space qs)) (flag : Bool) (s : Stream)
    (h : Input qs X s) :
    let D := fromTable flag (supp X) (C X)
    let out := canonicalRows (coordKey qs) (supp X) D s.length
    ∃ k, execute flag s = some ⟨qs,D,k⟩ ∧ canonicalWriter flag s = some (out.1,k+out.2) := by
  obtain ⟨xs,hp,rfl⟩ := h
  obtain ⟨hk,he,_⟩ := prepare_spec (coord_read qs) (coord_meter qs) X xs hp
  dsimp only
  rw [execute_eq,canonicalWriter,parseHead_spec]
  simp only [coordSolutions,allFromBits,splitRows_exact (coord_meter qs) _ _ xs hp,
    enumerateM,hk,he,Option.bind_eq_bind, Option.bind]
  exact ⟨_,rfl,rfl⟩

set_option maxHeartbeats 1200000 in
/-- The binary input specifies the full coordinate list and table. Each mask
    decodes to one normalized solution on the sorted support. -/
theorem canonicalWriter_spec (a : ℝ) (ha : 0 < a) :
    ∃ P : Polynomial ℕ, ∀ (qs : List ℕ) (X : Finset (Space qs)), X.Nonempty →
    (M X:ℝ) ≤ a*(X.card:ℝ)^(5/2:ℝ)*√(Real.log X.card) → ∀ flag s, Input qs X s →
    ∃ (rs : List Stream) (k : ℕ), canonicalWriter flag s = some (rs,k) ∧ rs.Nodup ∧
      (∀ r ∈ rs, r.length = (supp X).card) ∧
      rs.length = (restoreRows (supp X) rs).card ∧
      (∀ Y ∈ restoreRows (supp X) rs, C X = C Y) ∧
      (∀ Z : Finset (Space qs), C X = C Z → ∃! Y, Y ∈ restoreRows (supp X) rs ∧ related flag Z Y) ∧
      k ≤ P.eval s.length := by
  obtain ⟨P,hP⟩ := execute_spec a ha
  obtain ⟨Q,hQ⟩ := canonicalWriter_bound a ha
  refine ⟨P+Q,?_⟩
  intro qs X hx ht flag s hi
  obtain ⟨D,k,he,hs,hc,hk⟩ := hP qs X hx ht flag s hi
  obtain ⟨j,hj,ho⟩ := canonicalWriter_eq qs X flag s hi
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

/-- The same bit-string function works for all moduli, dimensions and positive sizes. -/
theorem canonical_15A :
    ∃ P : Polynomial ℕ, ∀ (qs : List ℕ) (X : Finset (Space qs)), X.Nonempty →
    (M X:ℝ) ≤ (X.card:ℝ)^(5/2:ℝ)/256 → ∀ s, Input qs X s →
    ∃ (r : Stream) (k : ℕ), canonicalWriter true s = some ([r],k) ∧ r.length = (supp X).card ∧
      C X = C (restore (supp X) r) ∧ Congruent X (restore (supp X) r) ∧
      (∀ Z : Finset (Space qs), C X = C Z → Congruent X Z) ∧ k ≤ P.eval s.length := by
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  obtain ⟨P,hP⟩ := canonicalWriter_spec (1 / √(log 2)) (by positivity)
  refine ⟨P,?_⟩
  intro qs X hx hm s hi
  obtain ⟨rs,k,he,_,hw,hn,hs,hc,hk⟩ := hP qs X hx (single_bound _ _ (card_pos.mpr hx) hm) true s hi
  rw [single_family X hm _ hs hc] at hn
  obtain ⟨r,rfl⟩ := List.length_eq_one_iff.mp hn
  have ht := hs (restore (supp X) r) (by simp [restoreRows])
  exact ⟨r,k,he,hw r (by simp),ht,uniqueness_real X _ ht hm,fun Z hz => uniqueness_real X Z hz hm,hk⟩

end PhaseRecovery.Tape
#print axioms PhaseRecovery.Tape.canonicalRows_spec
#print axioms PhaseRecovery.Tape.canonicalWriter_spec
#print axioms PhaseRecovery.Tape.canonical_15A
