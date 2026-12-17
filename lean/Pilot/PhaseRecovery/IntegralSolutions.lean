import Pilot.PhaseRecovery.Sweep

open Matrix Finset Module
namespace PhaseRecovery.Elim
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι]
variable {A : Matrix κ ι ℤ} {b : κ → ℤ} {t : State ι κ}

theorem free_entry (h : Valid A b t) (i : ι) (hi : i ∈ free t) (k : Option ι) :
    t.tab k i = if k = some i then t.den else 0 := by
  have e := congrFun (h.2.2 k) i
  have hi' := (mem_free t i).mp hi
  simpa [Matrix.mulVec,system,source,hi',dotProduct,Pi.single_apply] using e

def rational (A : Matrix κ ι ℤ) : Matrix κ ι ℚ := Matrix.of fun i j => (A i j : ℚ)

theorem free_bound (h : Valid A b t) (hs : Stopped A t) :
    (free t).card ≤ finrank ℚ (LinearMap.ker (rational A).mulVecLin) := by
  let v : ↥(free t) → LinearMap.ker (rational A).mulVecLin := fun j =>
    ⟨fun i => (t.tab (some j.val) i : ℚ),by
      apply LinearMap.mem_ker.mpr
      funext p
      have he := congrFun (hs j.val j.property) p
      change (∑ i, A p i * t.tab (some j.val) i) = 0 at he
      change (∑ i, (A p i : ℚ)*(t.tab (some j.val) i : ℚ)) = 0
      exact_mod_cast he⟩
  have hl : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let ev : LinearMap.ker (rational A).mulVecLin →ₗ[ℚ] ℚ :=
      (LinearMap.proj i.val).comp (LinearMap.ker (rational A).mulVecLin).subtype
    have he := congrArg ev hg
    rw [map_sum,map_zero] at he
    have hh (j : ↥(free t)) : ev (g j • v j) = if j = i then g i * t.den else 0 := by
      change g j * (t.tab (some j.val) i.val : ℚ) = _
      rw [free_entry h i.val i.property]
      by_cases hj : j = i
      · subst j; simp
      · simp [hj,show j.val ≠ i.val from fun hh => hj (Subtype.ext hh)]
    simp only [hh,sum_ite_eq',mem_univ,if_true] at he
    exact (mul_eq_zero.mp he).resolve_right (by exact_mod_cast h.1)
  simpa only [Fintype.card_coe] using hl.fintype_card_le_finrank

def mask (X : Finset ι) (i : ι) : ℤ := if i ∈ X then 1 else 0

def reconstruct (t : State ι κ) (J : Finset ι) := t.tab none + ∑ j ∈ J, t.tab (some j)

def readBits (t : State ι κ) (J : Finset ι) : Finset ι :=
  univ.filter fun i => reconstruct t J i = t.den

theorem system_injective (h : Valid A b t) {x y : ι → ℤ}
    (e : system A t.sel *ᵥ x = system A t.sel *ᵥ y) : x = y := by
  have hd : (system A t.sel).det ≠ 0 := h.2.1 ▸ h.1
  have he := scaled_unique (system A t.sel) 1 hd (x-y) 0 (by rw [Matrix.mulVec_sub,e];simp)
  simpa [sub_eq_zero] using he

theorem source_solution (X : Finset ι) (hx : A *ᵥ mask X = b) :
    source b t.sel none + ∑ j ∈ free t ∩ X, source b t.sel (some j) = system A t.sel *ᵥ mask X := by
  funext i
  rw [Pi.add_apply,Finset.sum_apply]
  cases hi : t.sel i with
  | none =>
    have hf := (mem_free t i).mpr hi
    simp [source,hi,Matrix.mulVec,system,dotProduct,Pi.single_apply,mask,hf]
  | some p =>
    have e : A p ⬝ᵥ mask X = b p := congrFun hx p
    simp [source,hi,Matrix.mulVec,system,e]

theorem reconstruct_solution (h : Valid A b t) (X : Finset ι) (hx : A *ᵥ mask X = b) :
    reconstruct t (free t ∩ X) = t.den • mask X := by
  apply system_injective h
  have he : system A t.sel *ᵥ (∑ j ∈ free t ∩ X, t.tab (some j)) =
      ∑ j ∈ free t ∩ X, system A t.sel *ᵥ t.tab (some j) :=
    map_sum (system A t.sel).mulVecLin _ _
  rw [reconstruct,Matrix.mulVec_add,he,Matrix.mulVec_smul]
  simp_rw [h.2.2]
  rw [← Finset.smul_sum,← smul_add,source_solution X hx]

theorem read_solution (h : Valid A b t) (X : Finset ι) (hx : A *ᵥ mask X = b) :
    readBits t (free t ∩ X) = X := by
  ext i
  simp only [readBits,mem_filter,mem_univ,true_and,reconstruct_solution h X hx,Pi.smul_apply,smul_eq_mul,mask]
  by_cases hi : i ∈ X <;> simp [hi,Ne.symm h.1]

def solutions (A : Matrix κ ι ℤ) (b : κ → ℤ) (order : List (κ × ι)) : Finset (Finset ι) :=
  let s := reduce A b order
  (free s).powerset.image (readBits s)

theorem solutions_spec (A : Matrix κ ι ℤ) (b : κ → ℤ) (order : List (κ × ι))
    (ho : ∀ z, z ∈ order) :
    (solutions A b order).card ≤ 2 ^ finrank ℚ (LinearMap.ker (rational A).mulVecLin) ∧
    ∀ X : Finset ι, A *ᵥ mask X = b → X ∈ solutions A b order := by
  obtain ⟨hv,hs⟩ := reduce_spec A b order ho
  constructor
  · refine card_image_le.trans ?_
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (free_bound hv hs)
  · intro X hx
    exact mem_image.mpr ⟨_,mem_powerset.mpr inter_subset_left,(read_solution hv X hx)⟩

end PhaseRecovery.Elim
#print axioms PhaseRecovery.Elim.free_bound
#print axioms PhaseRecovery.Elim.solutions_spec
