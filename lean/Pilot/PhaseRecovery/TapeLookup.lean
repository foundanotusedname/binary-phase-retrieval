import Pilot.PhaseRecovery.TapeRows

open Finset
namespace PhaseRecovery.Tape
open Uniform
variable {G : Type} {put : G → Stream} {get : Reader G}

/-- A scan compares bits in order and stops at the first difference. -/
def same : Stream → Stream → Bool × ℕ
  | [],[] => (true,1)
  | a::as,b::bs => if a = b then
      let z := same as bs
      (z.1,z.2+1) else (false,1)
  | _,_ => (false,1)

theorem same_spec (x y : Stream) : ((same x y).1 = true ↔ x = y) ∧ (same x y).2 ≤ y.length+1 := by
  induction x generalizing y with
  | nil => cases y <;> simp [same]
  | cons a xs ih =>
    cases y with
    | nil => simp [same]
    | cons b ys =>
      by_cases h : a = b
      · subst b
        simpa [same] using ih ys
      · simp [same,h]

theorem injective_key (h : Parses put get) : Function.Injective put := by
  intro a b he
  have h1 := h a []
  rw [he,h b] at h1
  exact (Prod.mk.inj (Option.some.inj h1)).1.symm

def scan (put : G → Stream) (q : Stream) : List (G × ℕ) → ℕ × ℕ
  | [] => (0,0)
  | x::xs =>
    let c := same q (put x.1)
    if c.1 then (x.2,c.2) else
      let r := scan put q xs
      (r.1,c.2+r.2)

theorem scan_cost (put : G → Stream) (q : Stream) (xs : List (G × ℕ)) :
    (scan put q xs).2 ≤ (dump put xs).length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have ht := (same_spec q (put x.1)).2
    change _ ≤ (row put x ++ dump put xs).length
    rw [List.length_append,row_length,scan]
    dsimp only
    split <;> dsimp only <;> omega

theorem scan_spec (h : Parses put get) (q : G) (xs : List (G × ℕ)) (T : G → ℕ)
    (hm : ∀ p ∈ xs, p.2 = T p.1) (hz : (∀ p ∈ xs, q ≠ p.1) → T q = 0) :
    (scan put (put q) xs).1 = T q := by
  induction xs with
  | nil => exact (hz (by simp)).symm
  | cons x xs ih =>
    rw [scan];dsimp only
    split
    · rename_i he
      have he' := injective_key h ((same_spec _ _).1.mp he)
      exact (hm x (by simp)).trans (congrArg T he'.symm)
    · rename_i hn
      apply ih (fun p hp => hm p (List.mem_cons_of_mem _ hp))
      intro hx
      apply hz
      intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact fun e => hn ((same_spec _ _).1.mpr (congrArg put e))
      · exact hx p hp

variable [DecidableEq G] [Inhabited G]

theorem dump_load (h : Parses put get) (S : Finset G) (T : G → ℕ) :
    dump put (load get (tape put S T)) = tape put S T := by
  rw [read_records h]
  have hm : ((records put S T).map (unpack get)).map (row put) = records put S T := by
    rw [List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro s hs
    obtain ⟨x,_,rfl⟩ := (record_iff put S T s).mp hs
    simp only [Function.comp_apply,unpack_row h,id]
  change (((records put S T).map (unpack get)).map (row put)).flatten = _
  rw [hm];rfl

def dictionary (put : G → Stream) (get : Reader G) (s : Stream) (q : G) :=
  scan put (put q) (load get s)

theorem dictionary_spec (h : Parses put get) (S : Finset G) (T : G → ℕ) (q : G) :
    (dictionary put get (tape put S T) q).1 = (if q ∈ S then T q else 0) ∧
    (dictionary put get (tape put S T) q).2 ≤ (tape put S T).length := by
  refine ⟨scan_spec h q _ (fun y => if y ∈ S then T y else 0) ?_ ?_,?_⟩
  · intro p hp
    obtain ⟨hk,he⟩ := (load_iff h S T p).mp hp
    exact he.trans (if_pos hk).symm
  · intro hn
    exact if_neg (fun hq => hn (q,T q) ((load_iff h S T _).mpr ⟨hq,rfl⟩) rfl)
  · exact (scan_cost put _ _).trans_eq (congrArg List.length (dump_load h S T) : (dump put (load get (tape put S T))).length = (tape put S T).length)

end PhaseRecovery.Tape
#print axioms PhaseRecovery.Tape.dictionary_spec
