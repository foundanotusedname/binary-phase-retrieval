import Pilot.PhaseRecovery.IntegralSolutions

open Matrix Finset Module
namespace PhaseRecovery.LinearPool
variable {G : Type*} [AddCommGroup G] [LinearOrder G]

def intDesign (V L : Finset G) : Matrix ↥(rows V (V \ L)) ↥(V \ L) ℤ :=
  Matrix.of fun d x => ↑(column L x.val d.val)

def intRhs (V L : Finset G) (T : G → ℕ) (d : ↥(rows V (V \ L))) : ℤ := ↑(T d.val - C L d.val)

def pivotOrder (V L : Finset G) : List (↥(rows V (V \ L)) × ↥(V \ L)) :=
  (univ.sort (· ≤ ·)).product (univ.sort (· ≤ ·))

theorem pivotOrder_all (V L : Finset G) (z : ↥(rows V (V \ L)) × ↥(V \ L)) :
    z ∈ pivotOrder V L := by
  obtain ⟨a,c⟩ := z
  simp [pivotOrder,List.mem_product]

theorem intDesign_cast (V L : Finset G) : Elim.rational (intDesign V L) = design V L := by
  ext i j
  simp [design,intDesign,Elim.rational]

def indicesIn (I X : Finset G) := I.attach.filter fun i => i.val ∈ X

def restore (V L : Finset G) (Y : Finset ↥(V \ L)) : Finset G := L ∪ Y.image Subtype.val

omit [AddCommGroup G] in
theorem restore_indices (X V L : Finset G) (hx : X ⊆ V) (hl : L ⊆ X) :
    restore V L (indicesIn (V \ L) X) = X := by
  ext x
  simp only [restore,indicesIn,mem_union,mem_image,mem_filter,mem_attach,true_and]
  constructor
  · rintro (hy | ⟨j,hj,rfl⟩)
    · exact hl hy
    · exact hj
  · intro h
    by_cases e : x ∈ L
    · exact Or.inl e
    · exact Or.inr ⟨⟨x,mem_sdiff.mpr ⟨hx h,e⟩⟩,h,rfl⟩

theorem intDesign_eq (X V L : Finset G) (hx : X ⊆ V) (hl : L ⊆ X) :
    intDesign V L *ᵥ Elim.mask (indicesIn (V \ L) X) = intRhs V L (C X) := by
  funext d
  apply (Int.cast_injective : Function.Injective ((↑) : ℤ → ℚ))
  have he := congrFun (matrix_eq X V L hx hl) d
  simpa [Matrix.mulVec,dotProduct,Elim.mask,indicesIn,intDesign,intRhs,design,rhs,bits] using he

def integerState (V L : Finset G) (T : G → ℕ) :=
  Elim.reduce (intDesign V L) (intRhs V L T) (pivotOrder V L)

def integerPool (V : Finset G) (T : G → ℕ) (B : ℕ) : Finset (Finset G) :=
  let L := forced V T
  let t := integerState V L T
  if (Elim.free t).card ≤ B then
    (Elim.free t).powerset.image fun J => restore V L (Elim.readBits t J)
  else ∅

theorem integerPool_card (V : Finset G) (T : G → ℕ) (B : ℕ) : (integerPool V T B).card ≤ 2^B := by
  unfold integerPool
  dsimp only
  split
  · rename_i h
    refine card_image_le.trans ?_
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) h
  · simp

theorem integerPool_complete (X V : Finset G) (hx : X ⊆ V) (hn : 2 ≤ X.card) (k : ℕ)
    (hk : V.card ≤ X.card + k) :
    X ∈ integerPool V (C X) (budget X.card (cap X.card k (E X)) (E X)) := by
  let L := forced V (C X)
  let t := integerState V L (C X)
  have hl : L ⊆ X := forced_sub X V hx
  obtain ⟨hv,hs⟩ := Elim.reduce_spec (intDesign V L) (intRhs V L (C X)) _ (pivotOrder_all V L)
  have he := Elim.free_bound hv hs
  rw [intDesign_cast] at he
  have hcap : (Elim.free t).card ≤ budget X.card (cap X.card k (E X)) (E X) :=
    he.trans (prop_4_2 X V hx hn k hk)
  unfold integerPool
  dsimp only
  rw [if_pos hcap]
  refine mem_image.mpr ⟨Elim.free t ∩ indicesIn (V \ L) X,mem_powerset.mpr inter_subset_left,?_⟩
  exact (congrArg (restore V L) (Elim.read_solution hv _ (intDesign_eq X V L hx hl))).trans
    (restore_indices X V L hx hl)

end PhaseRecovery.LinearPool
#print axioms PhaseRecovery.LinearPool.integerPool_complete
