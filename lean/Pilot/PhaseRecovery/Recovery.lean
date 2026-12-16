import Pilot.PhaseRecovery.Screen

open Finset
namespace PhaseRecovery
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- All candidates obtained from a finite sparse table, including singleton and pair trials. -/
def trials (S : Finset G) (T : G → ℕ) : Finset (Finset G) :=
  (S.image (fun d => ({0,d} : Finset G))) ∪
    ((S ×ˢ S).image fun p => screen T (candidatePool S p.1 p.2))

def recover (S : Finset G) (T : G → ℕ) : Finset (Finset G) :=
  (trials S T).filter (fun Y => verify S T Y = true)

theorem trials_card (S : Finset G) (T : G → ℕ) : (trials S T).card ≤ S.card + S.card^2 := by
  unfold trials
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le
    (card_image_le.trans (by rw [card_product,pow_two])))

theorem recover_sound (X Y : Finset G) (hy : Y ∈ recover (supp X) (C X)) : C X = C Y :=
  (verify_iff X Y).mp (mem_filter.mp hy).2

theorem recover_complete (X : Finset G) (hne : X.Nonempty) (hm : 256^2*M X^2 ≤ X.card^5) :
    (recover (supp X) (C X)).Nonempty := by
  by_cases hn : X.card ≤ 2
  · obtain ⟨d,hd,he⟩ := small_output X hne hn
    exact ⟨_,mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem _ hd),
      (verify_iff X _).mpr he⟩⟩
  obtain ⟨q,hq,r,hr,a,hsub,hb⟩ := good_candidate X (by omega) hm
  let Y := X.image (fun x => a+x)
  have he : C Y = C X := C_shift X a
  have hsc := screen_eq Y _ hsub hb
  rw [he] at hsc
  exact ⟨Y,mem_filter.mpr ⟨mem_union_right _ (mem_image.mpr
    ⟨(q,r),mem_product.mpr ⟨hq,hr⟩,hsc⟩),(verify_iff X Y).mpr he.symm⟩⟩

/-- Both existence and correctness of every accepted output of the finite procedure. -/
theorem recovery_15A (X : Finset G) (hne : X.Nonempty) (hm : 256^2*M X^2 ≤ X.card^5) :
    (recover (supp X) (C X)).Nonempty ∧
    (∀ Y ∈ recover (supp X) (C X), C X = C Y ∧ Congruent X Y) ∧
    (recover (supp X) (C X)).card ≤ (supp X).card + (supp X).card^2 := by
  refine ⟨recover_complete X hne hm,?_,(card_filter_le _ _).trans (trials_card _ _)⟩
  intro Y hy
  have he := recover_sound X Y hy
  exact ⟨he,uniqueness_15A X Y he hm⟩

end PhaseRecovery
#print axioms PhaseRecovery.recovery_15A
