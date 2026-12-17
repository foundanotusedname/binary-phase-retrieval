import Pilot.PhaseRecovery.TapeMarks

open Finset
namespace PhaseRecovery.Tape
open Uniform
variable {G : Type} [LinearOrder G] {put : G → Stream} {get : Reader G}

def makeRows (put : G → Stream) (S : Finset G) : List (Finset G) → List Stream × ℕ
  | [] => ([],0)
  | Y::ys =>
    let t := writeMark put (Y.sort (· ≤ ·)) (S.sort (· ≤ ·))
    let r := makeRows put S ys
    (t.1::r.1,t.2+r.2)

variable [Inhabited G]

theorem makeRows_spec (h : Parses put get) (S : Finset G) (T : G → ℕ)
    (ys : List (Finset G)) (hy : ∀ Y ∈ ys, Y ⊆ S) :
    (makeRows put S ys).1 = ys.map (mark S) ∧
    (makeRows put S ys).2 ≤ ys.length*(S.card*((tape put S T).length+2)) := by
  induction ys with
  | nil => simp [makeRows]
  | cons Y ys ih =>
    obtain ⟨ha,hb⟩ := mark_cost h S Y T (hy Y (by simp))
    obtain ⟨hc,hd⟩ := ih (fun Z hz => hy Z (List.mem_cons_of_mem _ hz))
    rw [makeRows,List.map_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (ys.length*_)]
    exact ⟨congrArg₂ List.cons ha hc,Nat.add_le_add hb hd⟩

def outputCost (w L n : ℕ) := n*(w*(L+2)) + n*(2*(n*w)+n+1) + n*w

def writeRows (put : G → Stream) (S : Finset G) (ys : List (Finset G)) :=
  let a := makeRows put S ys
  let b := orderRows a.1
  (b.1,a.2+b.2+b.1.flatten.length)

/-- Any repetition-free traversal of the enumerator has the same sorted output.
    The bound includes the bit scans, row comparisons and final serialization. -/
theorem writeRows_spec (h : Parses put get) (S : Finset G) (T : G → ℕ)
    (ys : List (Finset G)) (hn : ys.Nodup) (hy : ∀ Y ∈ ys, Y ⊆ S) :
    (writeRows put S ys).1 = exportRows S ys.toFinset ∧
    (writeRows put S ys).2 ≤ outputCost S.card (tape put S T).length ys.length := by
  have hy' : ∀ Y ∈ ys.toFinset, Y ⊆ S := fun Y hyY => hy Y (List.mem_toFinset.mp hyY)
  obtain ⟨ha,hb⟩ := makeRows_spec h S T ys hy
  obtain ⟨_,hn',hc,hd⟩ := export_spec S ys.toFinset hy'
  rw [List.toFinset_card_of_nodup hn] at hc
  have hi : Set.InjOn (mark S) {Y | Y ∈ ys} := by
    intro Y hY Z hZ e
    have hv := congrArg (restore S) e
    rwa [restore_mark (hy Y hY),restore_mark (hy Z hZ)] at hv
  have hp : (ys.map (mark S)).Perm (exportRows S ys.toFinset) := by
    apply List.perm_of_nodup_nodup_toFinset_eq (hn.map_on (fun _ a _ b e => hi a b e)) hn'
    ext s
    simp only [exportRows,Finset.sort_toFinset,List.mem_toFinset,List.mem_map,Finset.mem_image]
  have he := List.eq_of_perm_of_sorted ((orderRows_perm _).trans hp) (orderRows_sorted _) (Finset.sort_sorted _ _)
  have hf := flat_size _ _ hd
  rw [hc] at hf
  have ht := orderRows_cost (ys.map (mark S))
  rw [hp.flatten.length_eq,hf,List.length_map] at ht
  dsimp only [writeRows,outputCost]
  rw [ha,he,hf]
  exact ⟨rfl,Nat.add_le_add (Nat.add_le_add hb ht) le_rfl⟩

end PhaseRecovery.Tape
#print axioms PhaseRecovery.Tape.makeRows_spec
#print axioms PhaseRecovery.Tape.writeRows_spec
