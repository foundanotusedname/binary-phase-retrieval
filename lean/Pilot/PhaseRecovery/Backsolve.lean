import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Finset Module Matrix
namespace PhaseRecovery.LinearPool
variable {ι κ : Type*} [Fintype ι]

/-- Select coordinate functionals separating zero by cutting down the subspace one dimension at a time. -/
theorem separating (K : Submodule ℚ (ι → ℚ)) :
    ∃ J : Finset ι, J.card ≤ finrank ℚ K ∧ ∀ v ∈ K, (∀ i ∈ J, v i = 0) → v = 0 := by
  classical
  suffices ∀ n : ℕ, ∀ S : Submodule ℚ (ι → ℚ), finrank ℚ S ≤ n →
      ∃ J : Finset ι, J.card ≤ n ∧ ∀ v ∈ S, (∀ i ∈ J, v i = 0) → v = 0 from
    this _ K le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hn
    by_cases hs : ∀ v ∈ S, v = 0
    · exact ⟨∅,by simp,fun v hv _ => hs v hv⟩
    push_neg at hs
    obtain ⟨x,hx,hne⟩ := hs
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! e
      exact hne (funext e)
    let T := S ⊓ LinearMap.ker (LinearMap.proj i : (ι → ℚ) →ₗ[ℚ] ℚ)
    have hlt : T < S := by
      refine ⟨inf_le_left,fun hc => hi ?_⟩
      exact (show x ∈ T from hc hx).2
    have hd := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨J,hJ,hsep⟩ := ih _ (hd.trans_le hn) T le_rfl
    refine ⟨insert i J, (card_insert_le _ _).trans (by omega), ?_⟩
    intro v hv hz
    exact hsep v ⟨hv,hz i (mem_insert_self _ _)⟩ fun j hj => hz j (mem_insert_of_mem hj)

def observe (A : Matrix κ ι ℚ) (J : Finset ι) : (ι → ℚ) →ₗ[ℚ] ((κ → ℚ) × (↥J → ℚ)) :=
  A.mulVecLin.prod (LinearMap.pi fun i : ↥J => LinearMap.proj i.val)

theorem backsolve (A : Matrix κ ι ℚ) :
    ∃ J : Finset ι, J.card ≤ finrank ℚ (LinearMap.ker A.mulVecLin) ∧
      ∃ B : ((κ → ℚ) × (↥J → ℚ)) →ₗ[ℚ] (ι → ℚ),
        ∀ v : ι → ℚ, B (A *ᵥ v,fun i => v i.val) = v := by
  obtain ⟨J,hj,hs⟩ := separating (LinearMap.ker A.mulVecLin)
  have h : LinearMap.ker (observe A J) = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    have hzero := LinearMap.mem_ker.mp hv
    refine hs v (LinearMap.mem_ker.mpr (congrArg Prod.fst hzero)) ?_
    intro i hi
    exact congrFun (congrArg Prod.snd hzero) ⟨i,hi⟩
  obtain ⟨B,hb⟩ := LinearMap.exists_leftInverse_of_injective _ h
  exact ⟨J,hj,B,fun v => DFunLike.congr_fun hb v⟩

noncomputable def freeSet (A : Matrix κ ι ℚ) := (backsolve A).choose

noncomputable def solver (A : Matrix κ ι ℚ) := (backsolve A).choose_spec.2.choose

noncomputable def candidates (A : Matrix κ ι ℚ) (b : κ → ℚ) : Finset (ι → ℚ) := by
  classical
  exact (freeSet A).powerset.image fun J => solver A (b,fun i => if i.val ∈ J then 1 else 0)

theorem candidates_card (A : Matrix κ ι ℚ) (b : κ → ℚ) :
    (candidates A b).card ≤ 2 ^ finrank ℚ (LinearMap.ker A.mulVecLin) := by
  classical
  refine card_image_le.trans ?_
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) (backsolve A).choose_spec.1

theorem candidates_complete (A : Matrix κ ι ℚ) (b : κ → ℚ) (v : ι → ℚ)
    (he : A *ᵥ v = b) (hv : ∀ i, v i = 0 ∨ v i = 1) : v ∈ candidates A b := by
  classical
  let J := (freeSet A).filter fun i => v i = 1
  refine mem_image.mpr ⟨J,mem_powerset.mpr (filter_subset _ _),?_⟩
  have eq : (fun i : ↥(freeSet A) => if i.val ∈ J then (1:ℚ) else 0) = fun i => v i.val := by
    funext i
    rcases hv i.val with h | h <;> simp [J,h,i.property]
  rw [← he]
  refine Eq.trans (congrArg (fun w => solver A (A *ᵥ v,w)) eq) ?_
  exact (backsolve A).choose_spec.2.choose_spec v
end PhaseRecovery.LinearPool
#print axioms PhaseRecovery.LinearPool.candidates_card
#print axioms PhaseRecovery.LinearPool.candidates_complete

