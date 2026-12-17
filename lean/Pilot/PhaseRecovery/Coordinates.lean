import Pilot.PhaseRecovery.InputTable
import Mathlib.Data.ZMod.Basic

open Finset
namespace PhaseRecovery.LinearPool
variable {G : Type*} [AddCommGroup G] [LinearOrder G]

theorem pool_subset (V : Finset G) (T : G → ℕ) (B : ℕ) {Y : Finset G}
    (hy : Y ∈ integerPool V T B) : Y ⊆ V := by
  unfold integerPool at hy
  dsimp only at hy
  split at hy
  · obtain ⟨J,_,rfl⟩ := mem_image.mp hy
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact (mem_filter.mp h).1
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact (mem_sdiff.mp j.property).1
  · simp at hy

theorem trial_subset (S : Finset G) (h0 : 0 ∈ S) (T : G → ℕ) (k B : ℕ)
    {Y : Finset G} (hy : Y ∈ integerTrials S T k B) : Y ⊆ S := by
  rcases mem_union.mp hy with h|h
  · obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    exact insert_subset h0 (singleton_subset_iff.mpr hd)
  · obtain ⟨p,_,hp⟩ := mem_biUnion.mp h
    dsimp only at hp
    split at hp
    · exact (pool_subset _ _ _ hp).trans (filter_subset _ _)
    · simp at hp

theorem scan_subset (S : Finset G) (h0 : 0 ∈ S) (T : G → ℕ) (i : G ⊕ G × G)
    (hi : i ∈ Scan.indices S) : (Scan.trial S T i).1 ⊆ S := by
  cases i with
  | inl d =>
    have hd : d ∈ S := by simpa [Scan.indices] using hi
    exact insert_subset h0 (singleton_subset_iff.mpr hd)
  | inr p =>
    simp only [Scan.trial,Scan.prune,Scan.select,Scan.anchor]
    exact (filter_subset _ _).trans (filter_subset _ _)

/-- A projected key is recorded using its magnitude and one sign bit.
The largest unreduced intermediate uses three input coordinates. -/
theorem integer_width (S : Finset G) (f : G →+ ℤ) (L : ℕ)
    (hf : ∀ x ∈ S, (f x).natAbs.size ≤ L) {x y z : G}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    (f (x-y)).natAbs.size ≤ L+1 ∧ (f (x+(y-z))).natAbs.size ≤ L+2 ∧
    (f (x-(y-z))).natAbs.size ≤ L+2 := by
  have ha := Nat.size_le.mp (hf x hx)
  have hb := Nat.size_le.mp (hf y hy)
  have hc := Nat.size_le.mp (hf z hz)
  simp only [map_add,map_sub,Nat.size_le,pow_add]
  norm_num
  omega

theorem trial_width (X : Finset G) (hn : X.Nonempty) (f : G →+ ℤ) (L : ℕ)
    (hf : ∀ d ∈ supp X, (f d).natAbs.size ≤ L) (T : G → ℕ) (k B : ℕ) :
    ∀ Y ∈ integerTrials (supp X) T k B, ∀ i ∈ Y, ∀ d ∈ supp Y,
      (f (i+d)).natAbs.size ≤ L+2 ∧ (f (i-d)).natAbs.size ≤ L+2 := by
  obtain ⟨a,ha⟩ := hn
  have h0 : 0 ∈ supp X := by simpa using pair_diff ha ha
  intro Y hY i hi d hd
  have hs := trial_subset _ h0 _ _ _ hY
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hd
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  exact (integer_width _ f L hf (hs hi) (hs hy) (hs hx)).2

/-- For a cyclic coordinate use the least nonnegative residue after each
binary operation. A sum or difference before reduction needs one extra bit. -/
theorem cyclic_width {q : ℕ} [NeZero q] (x y : ZMod q) :
    (x+y).val.size ≤ q.size ∧ (x-y).val.size ≤ q.size ∧
    (x.val+y.val).size ≤ q.size+1 ∧ ((x.val:ℤ)-y.val).natAbs.size ≤ q.size := by
  have h0 := x.val_lt
  have h1 := y.val_lt
  have h2 := Nat.lt_size_self q
  refine ⟨Nat.size_le_size (x+y).val_lt.le,Nat.size_le_size (x-y).val_lt.le,?_,?_⟩
  · rw [Nat.size_le,pow_succ]; omega
  · rw [Nat.size_le]; omega

end PhaseRecovery.LinearPool
#print axioms PhaseRecovery.LinearPool.trial_width
#print axioms PhaseRecovery.LinearPool.cyclic_width
