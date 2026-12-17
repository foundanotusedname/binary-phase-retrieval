import Pilot.PhaseRecovery.TapeHeader

open Finset
namespace PhaseRecovery.Tape
open Uniform LinearPool Encoding
variable {G : Type} [LinearOrder G]

def flags (xs : List G) (Y : Finset G) : Stream := xs.map (fun x => decide (x ∈ Y))

theorem mask_flags (xs : List G) (Y : Finset G) (x : G) :
    x ∈ mask xs (flags xs Y) ↔ x ∈ xs ∧ x ∈ Y := by
  induction xs with
  | nil => simp [mask]
  | cons y xs ih =>
    change x ∈ mask (y::xs) (decide (y ∈ Y)::flags xs Y) ↔ _
    by_cases hy : y ∈ Y
    · by_cases he : x = y
      · subst x; simp [mask,hy]
      · simp [mask,hy,he,ih]
    · by_cases he : x = y
      · subst x;simp [mask,hy,ih]
      · simp [mask,hy,he,ih]

def mark (S Y : Finset G) := flags (S.sort (· ≤ ·)) Y

def restore (S : Finset G) (s : Stream) := (mask (S.sort (· ≤ ·)) s).toFinset

theorem restore_mark {S Y : Finset G} (h : Y ⊆ S) : restore S (mark S Y) = Y := by
  ext x
  simp only [restore,mark,List.mem_toFinset,mask_flags,Finset.mem_sort]
  exact ⟨And.right,fun hy => ⟨h hy,hy⟩⟩

def exportRows (S : Finset G) (D : Finset (Finset G)) : List Stream :=
  (D.image (mark S)).sort (· ≤ ·)

def restoreRows (S : Finset G) (rs : List Stream) := (rs.map (restore S)).toFinset

theorem export_spec (S : Finset G) (D : Finset (Finset G)) (h : ∀ Y ∈ D, Y ⊆ S) :
    restoreRows S (exportRows S D) = D ∧ (exportRows S D).Nodup ∧
    (exportRows S D).length = D.card ∧ (∀ r ∈ exportRows S D, r.length = S.card) := by
  have hi : Set.InjOn (mark S) D := by
    intro A ha B hb e
    have he := congrArg (restore S) e
    rwa [restore_mark (h A ha),restore_mark (h B hb)] at he
  refine ⟨?_,Finset.sort_nodup _ _,?_,?_⟩
  · ext Y
    simp only [restoreRows,exportRows,List.mem_toFinset,List.mem_map,Finset.mem_sort,mem_image]
    constructor
    · rintro ⟨s,⟨Z,hz,rfl⟩,rfl⟩
      rwa [restore_mark (h Z hz)]
    · intro hy
      exact ⟨_,⟨Y,hy,rfl⟩,restore_mark (h Y hy)⟩
  · rw [exportRows,Finset.length_sort,card_image_of_injOn hi]
  · intro r hr
    rw [exportRows,Finset.mem_sort] at hr
    obtain ⟨Y,_,rfl⟩ := mem_image.mp hr
    simp only [mark,flags,List.length_map,Finset.length_sort]

theorem flat_size (rs : List Stream) (w : ℕ) (h : ∀ r ∈ rs, r.length = w) :
    rs.flatten.length = rs.length*w := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatten_cons,List.length_append,h r (by simp),ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      List.length_cons,Nat.succ_mul,Nat.add_comm]

variable [AddCommGroup G]

theorem canonical_anchored (flag : Bool) (Y : Finset G) :
    orderedKey flag Y = ∅ ∨ 0 ∈ orderedKey flag Y := by
  unfold orderedKey
  split
  · next hn =>
      right
      obtain ⟨Z,hz,e⟩ := mem_image.mp (min'_mem (codes flag Y) hn)
      rw [← e,Finset.sort_toFinset]
      exact (normalized_iff.mp hz).2
  · exact Or.inl rfl

theorem output_subset (flag : Bool) (X : Finset G) (hx : X.Nonempty) :
    ∀ Y ∈ fromTable flag (supp X) (C X), Y ⊆ supp X := by
  intro Y hy
  have he := (fromTable_16B flag X hx (C X) (fun _ _ => rfl)).1 Y hy
  rw [same_supp he]
  unfold fromTable at hy
  obtain ⟨Z,_,rfl⟩ := mem_image.mp hy
  rcases canonical_anchored flag Z with hz|hz
  · rw [hz]; exact empty_subset _
  · exact anchored_subset hz

end PhaseRecovery.Tape
#print axioms PhaseRecovery.Tape.export_spec
#print axioms PhaseRecovery.Tape.output_subset
