import Pilot.PhaseRecovery.TapeRealize

open Finset Real
namespace PhaseRecovery.Tape.KeyExpr
open Uniform LinearPool

/-- Cost of one table operation in the bounded-key representation. Allow a
full comparison and fetch, a read of a matrix cell and quadratic arithmetic
on the count and index fields. Elimination already bills squared precision. -/
def rowRate (t : ℕ) : ℕ :=
  20 + queryCap t 4 + fetchCap t 4 + (2*t+1) + t^2*(2*t+1) + (20*(t+2))^2

/-- The unpruned assignment count also covers duplicates, including the
small-set branch. Materializing, sorting and comparing lists may scan every
pair, every mask position and every coordinate of a support key. -/
def bitBill (t init core branches : ℕ) : ℕ :=
  init + core * rowRate t + (t+t^2*branches+1)^2 * (t+1)^4 * rowRate t

theorem rate_poly : ∃ R : Polynomial ℕ, ∀ t : ℕ, R.eval t = rowRate t := by
  let x := (Polynomial.X : Polynomial ℕ)
  let f := 4*(x*(20*(x+4+1)^2))+x*(2*(x+4)+2)+2*x
  let q := 2*(4*(x*(20*(x+4+1)^2))) + (x*(2*(x+4)+2)+1)
  refine ⟨20 + q + f + (2*x+1) + x^2*(2*x+1) + (20*(x+2))^2,?_⟩
  intro t
  simp only [rowRate,queryCap,fetchCap,Bits.unitCost,x,f,q,Polynomial.eval_add,Polynomial.eval_pow,
    Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one]


theorem fetch_list_cost (qs : List ℕ) (X : Finset (Space qs)) (s : Stream)
    (hi : Input qs X s) (es : List (KeyExpr (Space qs)))
    (ha : ∀ e ∈ es, e.over (supp X) ∧ e.ops ≤ 4) :
    let r := batch s.length (tape (coordKey qs) (supp X) (C X)) es
    r.1 = es.map (fun e => C X e.eval) ∧ r.2 ≤ es.length * rowRate s.length := by
  obtain ⟨he,hc⟩ := batch_spec (qs := qs) X s hi es ha
  exact ⟨he,hc.trans (Nat.mul_le_mul_left _ (by unfold rowRate; omega))⟩

theorem compare_cost (qs : List ℕ) (X : Finset (Space qs)) (s : Stream)
    (hi : Input qs X s) (a b : KeyExpr (Space qs))
    (ha : a.over (supp X)) (hb : b.over (supp X)) (h₁ : a.ops ≤ 4) (h₂ : b.ops ≤ 4) :
    ((compareKeys s.length a b).1 = true ↔ a.eval = b.eval) ∧
    (compareKeys s.length a b).2 ≤ rowRate s.length := by
  obtain ⟨he,hc⟩ := compareKeys_spec X s hi a b ha hb h₁ h₂
  exact ⟨he,hc.trans (by unfold rowRate; omega)⟩

set_option maxHeartbeats 1800000 in
theorem enumeration_bit_bound (a : ℝ) (ha : 0 < a) :
    ∃ P : Polynomial ℕ, ∀ (qs : List ℕ) (X : Finset (Space qs)), X.Nonempty →
      (M X:ℝ) ≤ a*(X.card:ℝ)^(5/2:ℝ)*√(Real.log X.card) → ∀ flag s, Input qs X s →
      ∃ (bs rs : List Stream) (i k : ℕ), allPools s = some (bs,i) ∧
        canonicalWriter flag s = some (rs,k) ∧ bs.length = (supp X).card^2 ∧
        (∀ b ∈ bs, b.length = (supp X).card) ∧
        restoreRows (supp X) rs = fromRows flag (supp X) (C X) bs ∧
        rs.Nodup ∧ (∀ r ∈ rs, r.length = (supp X).card) ∧
        rs.length ≤ (supp X).card+(supp X).card^2*2^freeBudget X ∧
        (∀ Y ∈ restoreRows (supp X) rs, C X = C Y) ∧
        (∀ Z : Finset (Space qs), C X = C Z → ∃! Y, Y ∈ restoreRows (supp X) rs ∧ related flag Z Y) ∧
        bitBill s.length i k (2^freeBudget X) ≤ P.eval s.length := by
  obtain ⟨A,hA⟩ := allCap_polynomial
  obtain ⟨R,hR⟩ := rate_poly
  obtain ⟨B,hB⟩ := canonicalWriter_spec a ha
  obtain ⟨d,hd⟩ := uniform_choices a ha
  let x := (Polynomial.X : Polynomial ℕ)
  refine ⟨A + B*R + (x+x^2*x^d+1)^2*(x+1)^4*R,?_⟩
  intro qs X hx ht flag s hi
  obtain ⟨bs,i,hi',hl,hw,hcost,hbs⟩ := allPools_spec qs X s hi
  obtain ⟨rs,k,hk,hn,hw',hl',hs,hc,hk'⟩ := hB qs X hx ht flag s hi
  have he : restoreRows (supp X) rs = fromTable flag (supp X) (C X) := by
    obtain ⟨j,_,ho⟩ := canonicalWriter_eq qs X flag s hi
    obtain ⟨Q,hQ⟩ := canonicalWriter_bound a ha
    obtain ⟨heq,_⟩ := hQ qs X hx ht flag s hi
    rw [heq] at ho
    have eq := congrArg Prod.fst (Option.some.inj (hk.symm.trans ho))
    rw [show rs = _ from eq]
    exact (export_spec _ _ (output_subset flag X hx)).1
  refine ⟨bs,rs,i,k,hi',hk,hl,hw,?_,hn,hw',?_,hs,hc,?_⟩
  · rw [fromRows_eq flag X bs hbs,he]
  · rw [hl',he]
    exact (fromTable_16B flag X hx (C X) (fun _ _ => rfl)).2.2
  · have hpow := (hd _ X hx ht).trans (Nat.pow_le_pow_left (input_support qs X s hi) d)
    simp only [bitBill,x,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_one,hA,hR]
    exact Nat.add_le_add (Nat.add_le_add hcost (Nat.mul_le_mul_right _ hk'))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hpow) _) _) _)))

end PhaseRecovery.Tape.KeyExpr
#print axioms PhaseRecovery.Tape.KeyExpr.enumeration_bit_bound
