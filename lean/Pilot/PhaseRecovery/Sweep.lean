import Pilot.PhaseRecovery.Bareiss

open Matrix Finset
namespace PhaseRecovery.Elim
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι]

def free (t : State ι κ) := univ.filter fun j => t.sel j = none

omit [DecidableEq ι] in
@[simp] theorem mem_free (t : State ι κ) (j : ι) : j ∈ free t ↔ t.sel j = none := by
  simp [free]

theorem free_advance (A : Matrix κ ι ℤ) (b : κ → ℤ) (t : State ι κ) (p : κ) (j : ι) :
    free (advance A b t p j) = (free t).erase j := by
  ext i
  by_cases he : i = j <;> simp [advance,he]

def good (A : Matrix κ ι ℤ) (b : κ → ℤ) (t : State ι κ) (z : κ × ι) : Bool :=
  decide (t.sel z.2 = none ∧ res A b t z.1 (some z.2) ≠ 0)

def sweep (A : Matrix κ ι ℤ) (b : κ → ℤ) (order : List (κ × ι)) : ℕ → State ι κ → State ι κ
  | 0, t => t
  | n+1, t => match order.find? (good A b t) with
    | none => t
    | some z => sweep A b order n (advance A b t z.1 z.2)

def Stopped (A : Matrix κ ι ℤ) (t : State ι κ) : Prop :=
  ∀ j ∈ free t, A *ᵥ t.tab (some j) = 0

theorem sweep_spec (A : Matrix κ ι ℤ) (b : κ → ℤ) (order : List (κ × ι))
    (ho : ∀ z, z ∈ order) (n : ℕ) (t : State ι κ) (ht : Valid A b t)
    (hs : (free t).card ≤ n) :
    Valid A b (sweep A b order n t) ∧ Stopped A (sweep A b order n t) := by
  induction n generalizing t with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    rw [sweep]
    refine ⟨ht,fun j hj => ?_⟩
    rw [he] at hj
    simp at hj
  | succ n ih =>
    rw [sweep]
    split
    · rename_i hn
      refine ⟨ht,?_⟩
      intro j hj
      funext p
      have hz := List.find?_eq_none.mp hn (p,j) (ho (p,j))
      simpa [good,(mem_free _ _).mp hj,res,Matrix.mulVec] using hz
    · rename_i z hz
      have he := List.find?_some hz
      have hv : t.sel z.2 = none ∧ res A b t z.1 (some z.2) ≠ 0 := of_decide_eq_true he
      apply ih _ (valid_step ht _ _ hv.1 hv.2)
      rw [free_advance,card_erase_of_mem ((mem_free _ _).mpr hv.1)]
      omega

def reduce (A : Matrix κ ι ℤ) (b : κ → ℤ) (order : List (κ × ι)) : State ι κ :=
  sweep A b order (Fintype.card ι) (initial ι κ)

theorem reduce_spec (A : Matrix κ ι ℤ) (b : κ → ℤ) (order : List (κ × ι))
    (ho : ∀ z, z ∈ order) : Valid A b (reduce A b order) ∧ Stopped A (reduce A b order) :=
  sweep_spec A b order ho _ _ (start A b) (card_le_univ _)

end PhaseRecovery.Elim
#print axioms PhaseRecovery.Elim.reduce_spec
