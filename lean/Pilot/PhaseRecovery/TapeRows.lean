import Pilot.PhaseRecovery.TapeRead

open Finset
namespace PhaseRecovery.Tape
open Uniform
variable {G : Type}

abbrev Reader (G : Type) := Stream → Option (G × Stream)

def Parses (put : G → Stream) (get : Reader G) : Prop :=
  ∀ x rest, get (put x ++ rest) = some (x,rest)

def row (put : G → Stream) (x : G × ℕ) := put x.1 ++ natural x.2

def getRow (get : Reader G) (s : Stream) : Option ((G × ℕ) × Stream) := do
  let (x,t) ← get s
  let (n,r) ← getNat t
  return ((x,n),r)

variable {put : G → Stream} {get : Reader G}

theorem parse_row (h : Parses put get) : Parses (row put) (getRow get) := by
  rintro ⟨x,n⟩ tail
  simp [getRow,row,List.append_assoc,h x,getNat_append]

theorem row_length (put : G → Stream) (x : G × ℕ) :
    (row put x).length = (put x.1).length + (2*x.2.size+1) := by
  rw [row,List.length_append,natural_length]

def dump (put : G → Stream) (xs : List (G × ℕ)) : Stream := xs.flatMap (row put)

theorem count_le_length (put : G → Stream) (xs : List (G × ℕ)) : xs.length ≤ (dump put xs).length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    change (x::xs).length ≤ (row put x ++ dump put xs).length
    rw [List.length_cons,List.length_append,row_length];omega

/-- The fuel is the source length. Only the unconsumed suffix is passed on. -/
def parse (get : Reader G) : ℕ → Stream → List (G × ℕ)
  | 0,_ => []
  | k+1,s => if s = [] then [] else
    match getRow get s with
    | none => []
    | some (x,t) => x::parse get k t

theorem parse_dump (h : Parses put get) (xs : List (G × ℕ)) (k : ℕ) (hk : xs.length ≤ k) :
    parse get k (dump put xs) = xs := by
  induction xs generalizing k with
  | nil => cases k <;> simp [dump,parse]
  | cons x xs ih =>
    rw [List.length_cons] at hk
    cases k with
    | zero => omega
    | succ k =>
      have hn : row put x ++ dump put xs ≠ [] := by
        intro he
        have ht := congrArg List.length he
        rw [List.length_append,row_length,List.length_nil] at ht
        omega
      change parse get (k+1) (row put x ++ dump put xs) = _
      rw [parse,if_neg hn,parse_row h x (dump put xs)]
      exact congrArg (List.cons x) (ih k (by omega))

def load (get : Reader G) (s : Stream) := parse get s.length s

theorem load_dump (h : Parses put get) (xs : List (G × ℕ)) :
    load get (dump put xs) = xs := parse_dump h xs _ (count_le_length _ _)

variable [DecidableEq G] [Inhabited G]

def unpack (get : Reader G) (s : Stream) : G × ℕ :=
  ((getRow get s).getD ((default,0),[])).1

omit [DecidableEq G] in
theorem unpack_row (h : Parses put get) (x : G × ℕ) : unpack get (row put x) = x := by
  have ht := parse_row h x []
  rw [List.append_nil] at ht
  rw [unpack,ht];rfl

omit [Inhabited G] in
theorem record_iff (put : G → Stream) (S : Finset G) (T : G → ℕ) (s : Stream) :
    s ∈ records put S T ↔ ∃ x ∈ S, row put (x,T x) = s := by
  simp only [records,Finset.mem_sort,mem_image,row]

theorem read_records (h : Parses put get) (S : Finset G) (T : G → ℕ) :
    load get (tape put S T) = (records put S T).map (unpack get) := by
  have he : dump put ((records put S T).map (unpack get)) = tape put S T := by
    have hmap : ((records put S T).map (unpack get)).map (row put) = records put S T := by
      rw [List.map_map]
      refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
      intro s hs
      obtain ⟨x,_,rfl⟩ := (record_iff put S T s).mp hs
      simp only [Function.comp_apply,unpack_row h,id]
    change (((records put S T).map (unpack get)).map (row put)).flatten = _
    rw [hmap];rfl
  rw [← he,load_dump h]

theorem load_iff (h : Parses put get) (S : Finset G) (T : G → ℕ) (x : G × ℕ) :
    x ∈ load get (tape put S T) ↔ x.1 ∈ S ∧ x.2 = T x.1 := by
  rw [read_records h,List.mem_map]
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨y,hy,rfl⟩ := (record_iff put S T s).mp hs
    rw [unpack_row h]
    exact ⟨hy,rfl⟩
  · rintro ⟨hx,he⟩
    exact ⟨row put x,(record_iff put S T _).mpr ⟨x.1,hx,by rw [← he]⟩,unpack_row h x⟩

theorem load_keys (h : Parses put get) (S : Finset G) (T : G → ℕ) :
    ((load get (tape put S T)).map Prod.fst).toFinset = S := by
  ext x
  simp only [List.mem_toFinset,List.mem_map,load_iff h]
  exact ⟨fun ⟨y,hy,e⟩ => e ▸ hy.1,fun hx => ⟨(x,T x),⟨hx,rfl⟩,rfl⟩⟩

end PhaseRecovery.Tape
#print axioms PhaseRecovery.Tape.load_dump
#print axioms PhaseRecovery.Tape.load_iff
#print axioms PhaseRecovery.Tape.load_keys
