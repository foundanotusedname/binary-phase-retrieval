import Pilot.PhaseRecovery.TapeJoint

open Finset
namespace PhaseRecovery.Tape
open Uniform Bits

/-- Inputs have a common integral width. One operation needs at most one guard bit. -/
theorem span_step (qs : List ℕ) (x y : Space qs) {w : ℕ}
    (hx : spanBits qs x ≤ w) (hy : spanBits qs y ≤ w) (sub : Bool) :
    spanBits qs (if sub then x-y else x+y) ≤ w+1 := by
  induction qs with
  | nil => exact Nat.zero_le _
  | cons q qs ih =>
    cases q with
    | zero =>
      rw [spanBits,max_le_iff] at hx hy
      have ht := add_lt_add (word_of_size hx.1) (word_of_size hy.1)
      rw [← two_mul,← pow_succ'] at ht
      have hp : (x.1 + y.1).natAbs.size ≤ w+1 := by
        apply Nat.size_le.mpr
        have ha := (abs_add_le x.1 y.1).trans_lt ht
        rw [← Int.natCast_natAbs] at ha
        exact_mod_cast ha
      have hm : (x.1 - y.1).natAbs.size ≤ w+1 := by
        apply Nat.size_le.mpr
        have ha := (abs_sub x.1 y.1).trans_lt ht
        rw [← Int.natCast_natAbs] at ha
        exact_mod_cast ha
      have h := ih x.2 y.2 hx.2 hy.2
      cases sub
      · exact max_le hp h
      · exact max_le hm h
    | succ q =>
      rw [spanBits,max_le_iff] at hx hy
      have h := ih x.2 y.2 hx.2 hy.2
      have hq := hx.1.trans (Nat.le_succ w)
      cases sub <;> exact max_le hq h

/-- A signed straight-line expression records every occurrence of a key. -/
inductive KeyExpr (G : Type) where
  | key (x : G)
  | app (sub : Bool) (a b : KeyExpr G)

namespace KeyExpr
variable {G : Type} {qs : List ℕ}

def depth : KeyExpr G → ℕ
  | .key _ => 0
  | .app _ a b => max a.depth b.depth + 1

def ops : KeyExpr G → ℕ
  | .key _ => 0
  | .app _ a b => a.ops + b.ops + 1

def over (S : Finset G) : KeyExpr G → Prop
  | .key x => x ∈ S
  | .app _ a b => a.over S ∧ b.over S

def eval [AddCommGroup G] : KeyExpr G → G
  | .key x => x
  | .app sub a b => if sub then a.eval-b.eval else a.eval+b.eval

def runBits (w : ℕ) : KeyExpr (Space qs) → Space qs × ℕ
  | .key x => (x,0)
  | .app sub a b =>
    let u := a.runBits w
    let v := b.runBits w
    let r := mixedOp sub (w+max a.depth b.depth) qs u.1 v.1
    (r.1,u.2+v.2+r.2)

theorem runBits_spec (X : Finset (Space qs)) (s : Stream) (hi : Input qs X s)
    (a : KeyExpr (Space qs)) (ha : a.over (supp X)) :
    (a.runBits s.length).1 = a.eval ∧ spanBits qs a.eval ≤ s.length+a.depth ∧
    (a.runBits s.length).2 ≤ a.ops*(s.length * unitCost (s.length+a.depth)) := by
  have hq : qs.length ≤ s.length := by
    obtain ⟨xs,_,rfl⟩ := hi
    rw [List.length_append]
    have := header_count qs
    omega
  induction a with
  | key x =>
    simp only [runBits,eval,depth,ops,zero_mul,add_zero,le_refl,and_true,true_and]
    exact span_key qs X s hi ha
  | app sub a b ia ib =>
    rw [over] at ha
    obtain ⟨ea,sa,ca⟩ := ia ha.1
    obtain ⟨eb,sb,cb⟩ := ib ha.2
    have h₁ := sa.trans (Nat.add_le_add_left (le_max_left a.depth b.depth) s.length)
    have h₂ := sb.trans (Nat.add_le_add_left (le_max_right a.depth b.depth) s.length)
    obtain ⟨e,c⟩ := mixedOp_spec sub _ qs a.eval b.eval h₁ h₂
    simp only [runBits,ea,eb,eval,ops,depth,← Nat.add_assoc]
    refine ⟨e,span_step qs _ _ h₁ h₂ sub,?_⟩
    rw [Nat.succ_mul,add_mul]
    refine Nat.add_le_add (Nat.add_le_add (ca.trans ?_) (cb.trans ?_))
      (c.trans (Nat.mul_le_mul_right _ hq))
    · unfold unitCost
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      omega
    · unfold unitCost
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      omega

theorem depth_le_ops (a : KeyExpr G) : a.depth ≤ a.ops := by
  induction a with
  | key => exact le_rfl
  | app sub a b ia ib => simp only [depth,ops]; omega

end KeyExpr

/-- Length of a query's self-delimiting binary key, including all framing bits. -/
theorem key_span_bound (qs : List ℕ) (x : Space qs) {w : ℕ} (h : spanBits qs x ≤ w) :
    (coordKey qs x).length ≤ qs.length*(2*w+2) := by
  induction qs with
  | nil => simp [coordKey]
  | cons q qs ih =>
    cases q with
    | zero =>
      rw [spanBits,max_le_iff] at h
      have := ih x.2 h.2
      simp only [coordKey,pairKey,List.length_append,integer_length,List.length_cons]
      rw [Nat.succ_mul qs.length]
      omega
    | succ q =>
      rw [spanBits,max_le_iff] at h
      have := ih x.2 h.2
      have hz : x.1.val.size ≤ w := (Nat.size_le_size x.1.val_lt.le).trans h.1
      simp only [coordKey,pairKey,residue,List.length_append,natural_length,List.length_cons]
      rw [Nat.succ_mul qs.length]
      omega

namespace KeyExpr
variable {qs : List ℕ}

def compareKeys (w : ℕ) (a b : KeyExpr (Space qs)) : Bool × ℕ :=
  let u := a.runBits w
  let v := b.runBits w
  let r := same (coordKey qs u.1) (coordKey qs v.1)
  (r.1,u.2 + v.2 + r.2)

def queryCap (t k : ℕ) := 2*(k*(t*unitCost (t+k))) + (t*(2*(t+k)+2)+1)

theorem compareKeys_spec (X : Finset (Space qs)) (s : Stream) (hi : Input qs X s)
    (a b : KeyExpr (Space qs)) (ha : a.over (supp X)) (hb : b.over (supp X))
    {k : ℕ} (h₁ : a.ops ≤ k) (h₂ : b.ops ≤ k) :
    ((compareKeys s.length a b).1 = true ↔ a.eval = b.eval) ∧
    (compareKeys s.length a b).2 ≤ queryCap s.length k := by
  have hq : qs.length ≤ s.length := by
    obtain ⟨xs,_,rfl⟩ := hi
    rw [List.length_append]
    have := header_count qs
    omega
  obtain ⟨ea,_,ca⟩ := runBits_spec X s hi a ha
  obtain ⟨eb,sb,cb⟩ := runBits_spec X s hi b hb
  have hda := a.depth_le_ops.trans h₁
  have hdb := b.depth_le_ops.trans h₂
  have hl := key_span_bound qs b.eval (sb.trans (Nat.add_le_add_left hdb _))
  have h := same_spec (coordKey qs a.eval) (coordKey qs b.eval)
  simp only [compareKeys,ea,eb]
  refine ⟨h.1.trans (injective_key (coord_read qs)).eq_iff,?_⟩
  unfold queryCap
  rw [two_mul]
  refine Nat.add_le_add (Nat.add_le_add (ca.trans ?_) (cb.trans ?_))
    (h.2.trans (Nat.add_le_add_right (hl.trans (Nat.mul_le_mul_right _ hq)) _))
  · unfold unitCost
    gcongr
  · unfold unitCost
    gcongr

end KeyExpr
end PhaseRecovery.Tape
#print axioms PhaseRecovery.Tape.span_step
#print axioms PhaseRecovery.Tape.KeyExpr.runBits_spec
#print axioms PhaseRecovery.Tape.KeyExpr.depth_le_ops
#print axioms PhaseRecovery.Tape.key_span_bound
#print axioms PhaseRecovery.Tape.KeyExpr.compareKeys_spec
