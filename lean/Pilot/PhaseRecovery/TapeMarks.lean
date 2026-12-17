import Pilot.PhaseRecovery.TapeOutput

open Finset
namespace PhaseRecovery.Tape
open Uniform
variable {G : Type} [LinearOrder G] {put : G → Stream} {get : Reader G}

/-- Compare one query with successive serialized keys, including end markers. -/
def present (put : G → Stream) (q : G) : List G → Bool × ℕ
  | [] => (false,1)
  | y::ys =>
    let t := same (put q) (put y)
    if t.1 then (true,t.2) else
      let r := present put q ys
      (r.1,t.2+r.2)

theorem present_spec (h : Parses put get) (q : G) (ys : List G) :
    (present put q ys).1 = decide (q ∈ ys) ∧
    (present put q ys).2 ≤ (ys.map (fun y => (put y).length+1)).sum + 1 := by
  induction ys with
  | nil => simp [present]
  | cons y ys ih =>
    have he : (same (put q) (put y)).1 = true ↔ q = y :=
      (same_spec _ _).1.trans (injective_key h).eq_iff
    have hc := (same_spec (put q) (put y)).2
    rw [present,List.map_cons,List.sum_cons]
    dsimp only
    by_cases hy : q = y
    · subst y
      simp only [if_pos (he.mpr rfl),List.mem_cons,eq_self_iff_true,true_or,decide_true,true_and]; omega
    · simp only [if_neg (mt he.mp hy),List.mem_cons,hy,false_or,ih.1,true_and]; omega

def writeMark (put : G → Stream) (ys : List G) : List G → Stream × ℕ
  | [] => ([],0)
  | x::xs =>
    let t := present put x ys
    let r := writeMark put ys xs
    (t.1::r.1,t.2+1+r.2)

theorem writeMark_spec (h : Parses put get) (ys xs : List G) :
    (writeMark put ys xs).1 = flags xs ys.toFinset ∧
    (writeMark put ys xs).2 ≤ xs.length*((ys.map (fun y => (put y).length+1)).sum+2) := by
  induction xs with
  | nil => simp [writeMark,flags]
  | cons x xs ih =>
    obtain ⟨he,hc⟩ := present_spec h x ys
    rw [writeMark,List.length_cons,Nat.succ_mul]
    simp only [flags] at ih ⊢
    simp only [List.map_cons,List.mem_toFinset,he,ih.1,true_and]; omega

theorem mark_cost (h : Parses put get) [Inhabited G] (S Y : Finset G) (T : G → ℕ) (hy : Y ⊆ S) :
    let r := writeMark put (Y.sort (· ≤ ·)) (S.sort (· ≤ ·))
    r.1 = mark S Y ∧ r.2 ≤ S.card*((tape put S T).length+2) := by
  obtain ⟨he,hc⟩ := writeMark_spec h (Y.sort (· ≤ ·)) (S.sort (· ≤ ·))
  rw [Finset.sort_toFinset] at he
  rw [Finset.length_sort] at hc
  refine ⟨he,hc.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _))⟩
  let f : G → ℕ := fun y => (put y).length + 1
  have hu := size_input h S T f (fun _ => le_rfl)
  have hv : (∑ y ∈ Y, f y) ≤ (∑ y ∈ S, f y) := sum_le_sum_of_subset hy
  have hs := List.sum_toFinset f (Finset.sort_nodup (· ≤ ·) Y)
  rw [Finset.sort_toFinset] at hs
  exact hs.ge.trans (hv.trans hu)

end PhaseRecovery.Tape
#print axioms PhaseRecovery.Tape.present_spec
#print axioms PhaseRecovery.Tape.writeMark_spec
#print axioms PhaseRecovery.Tape.mark_cost
