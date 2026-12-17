import Pilot.PhaseRecovery.Frobenius
import Pilot.PhaseRecovery.GramEntries
import Pilot.PhaseRecovery.PoolBound

open Finset Matrix Module
namespace PhaseRecovery.LinearPool
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def design (V L : Finset G) : Matrix ↥(rows V (V \ L)) ↥(V \ L) ℚ :=
  Matrix.of fun d x => (column L x.val d.val : ℚ)

noncomputable def realGram (V L : Finset G) : Matrix ↥(V \ L) ↥(V \ L) ℝ :=
  Matrix.of fun x y => (gram (rows V (V \ L)) L x.val y.val : ℝ)

theorem gram_eq (V L : Finset G) :
    realGram V L = ((design V L).map (algebraMap ℚ ℝ))ᵀ * (design V L).map (algebraMap ℚ ℝ) := by
  ext x y
  simp only [realGram,Matrix.of_apply,gram,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.map_apply,design,Nat.cast_sum,Nat.cast_mul,map_natCast]
  exact sum_subtype _ (fun _ => Iff.rfl) _

theorem gram_energy (V L X : Finset G) (hl : L ⊆ X) :
    (∑ i, ∑ j ∈ univ.erase i, (realGram V L i j)^2) ≤
      ((80*(V \ L).card^2 + 32*(V \ L).card*E X : ℕ) : ℝ) := by
  let I := V \ L
  have h (i : ↥I) : (∑ j ∈ univ.erase i, (realGram V L i j)^2) ≤
      ((80*I.card + 32*E X : ℕ) : ℝ) := by
    let f := fun y => (gram (rows V I) L i.val y : ℝ)^2
    change (∑ j ∈ univ.erase i, f j.val) ≤ _
    have he : (∑ j ∈ univ.erase i, f j.val) = ∑ y ∈ I.erase i.val, f y := by
      rw [sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub i.property, sum_subtype I (fun y => Iff.rfl) f]
    rw [he]
    unfold f
    exact_mod_cast gram_row (rows V I) L X I hl i.val
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
  simp only [I,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact le_of_eq (by ring)

def budget (n w e : ℕ) : ℕ :=
  if 8*w ≤ n ∧ 256*w^4*(e+2*w^3) < n^4 then
    min w ((80*w^2+32*w*e)/n^2) else w

theorem rank_bound (X V L : Finset G) (hx : X ⊆ V) (hl : L ⊆ X) (hn : 2 ≤ X.card)
    {w : ℕ} (hw : (V \ L).card ≤ w) :
    finrank ℚ (LinearMap.ker (design V L).mulVecLin) ≤ budget X.card w (E X) := by
  have hwidth : finrank ℚ (LinearMap.ker (design V L).mulVecLin) ≤ w := by
    have h := LinearMap.finrank_range_add_finrank_ker (design V L).mulVecLin
    rw [finrank_pi,Fintype.card_coe] at h
    omega
  unfold budget
  split
  · rename_i tests
    refine le_min hwidth ?_
    have hd (x : ↥(V \ L)) : (X.card : ℝ) ≤ realGram V L x x := by
      exact Nat.cast_le.mpr (diagonal X V L hx hl hw tests.1 tests.2 x.val x.property).le
    have h := (nullity_frobenius _ _ (gram_eq V L) _ hd).trans (gram_energy V L X hl)
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < X.card^2)).mpr
    calc
      _ ≤ 80*(V \ L).card^2 + 32*(V \ L).card*E X := by exact_mod_cast h
      _ ≤ _ := by gcongr
  · exact hwidth

theorem prop_4_2 (X V : Finset G) (hx : X ⊆ V) (hn : 2 ≤ X.card) (k : ℕ)
    (hk : V.card ≤ X.card + k) :
    finrank ℚ (LinearMap.ker (design V (forced V (C X))).mulVecLin) ≤
      budget X.card (cap X.card k (E X)) (E X) :=
  rank_bound X V _ hx (forced_sub X V hx) hn (unknown_bound X V hx hn k hk)

end PhaseRecovery.LinearPool
#print axioms PhaseRecovery.LinearPool.prop_4_2

