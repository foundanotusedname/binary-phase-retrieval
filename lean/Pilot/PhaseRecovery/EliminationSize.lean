import Pilot.PhaseRecovery.IntegerPool

/-! Bound every live entry of the integer pivot algorithm, even when the input
system has more rows than columns or an inconsistent right hand side. -/
open Finset Matrix
namespace PhaseRecovery.Elim
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

def bits (n b : ℕ) := (n.size+b.size)*n+1

theorem square_size (M : Matrix ι ι ℤ) (b : ℕ) (hm : ∀ i j, |M i j| ≤ (b:ℤ)) :
    M.det.natAbs.size ≤ bits (Fintype.card ι) b := by
  let e := (Fintype.equivFin ι).symm
  have he := LinearPool.det_bit_size (M.submatrix e e) (fun i j => hm (e i) (e j))
  rw [Matrix.det_submatrix_equiv_self] at he
  exact he

theorem sys_bound (A : Matrix κ ι ℤ) {B : ℕ} (hb : 1 ≤ B)
    (ha : ∀ p i, |A p i| ≤ (B:ℤ)) (s : ι → Option κ) (i j : ι) :
    |system A s i j| ≤ (B:ℤ) := by
  cases h : s i with
  | none =>
    by_cases e : j = i <;> simp [system,h,Pi.single_apply,e] <;> omega
  | some p => simpa [system,h] using ha p j

theorem source_bound (b : κ → ℤ) {B : ℕ} (hb : 1 ≤ B)
    (hc : ∀ p, |b p| ≤ (B:ℤ)) (s : ι → Option κ) (k : Option ι) (i : ι) :
    |source b s k i| ≤ (B:ℤ) := by
  cases h : s i with
  | none => simp only [source,h,Option.elim_none]; split <;> norm_num <;> omega
  | some p => simp only [source,h,Option.elim_some]; split <;> simp [hc]

theorem state_size {A : Matrix κ ι ℤ} {b : κ → ℤ} {t : State ι κ} (h : Valid A b t)
    {B : ℕ} (hb : 1 ≤ B) (ha : ∀ p i, |A p i| ≤ (B:ℤ)) (hc : ∀ p, |b p| ≤ (B:ℤ)) :
    t.den.natAbs.size ≤ bits (Fintype.card ι) B ∧
    ∀ k i, (t.tab k i).natAbs.size ≤ bits (Fintype.card ι) B := by
  constructor
  · rw [h.2.1]
    exact square_size _ _ (sys_bound A hb ha _)
  intro k i
  rw [tab_cramer h,Matrix.cramer_apply]
  apply square_size
  intro j l
  by_cases he : l=i
  · subst l
    simpa using source_bound b hb hc t.sel k j
  · simpa [Matrix.updateCol_apply,he,Ne.symm he] using sys_bound A hb ha t.sel j l

theorem raw_size {A : Matrix κ ι ℤ} {b : κ → ℤ} {t : State ι κ} (h : Valid A b t)
    {B : ℕ} (hb : 1 ≤ B) (ha : ∀ p i, |A p i| ≤ (B:ℤ)) (hc : ∀ p, |b p| ≤ (B:ℤ))
    (p : κ) (j : ι) (hj : t.sel j = none) (hn : res A b t p (some j) ≠ 0)
    (k : Option ι) (i : ι) :
    (raw A b t p j k i).natAbs.size ≤ 2 * bits (Fintype.card ι) B := by
  have hu := valid_step h p j hj hn
  have hd := (state_size h hb ha hc).1
  have ht := (state_size hu hb ha hc).2 k i
  rw [exact_step h p j hj hn k,← tab_cramer hu,Pi.smul_apply,smul_eq_mul,Int.natAbs_mul]
  rw [Nat.size_le,two_mul,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp hd) (Nat.size_le.mp ht)

end PhaseRecovery.Elim
namespace PhaseRecovery.LinearPool
open PhaseRecovery.Elim
variable {G : Type*} [AddCommGroup G] [LinearOrder G]

theorem integer_bounds (X V L : Finset G) :
    (∀ p i, |intDesign V L p i| ≤ ((X.card+2:ℕ):ℤ)) ∧
    (∀ p, |intRhs V L (C X) p| ≤ ((X.card+2:ℕ):ℤ)) := by
  constructor
  · intro p i
    exact (matrix_coeff_bound L i.val p.val).trans (by omega)
  · intro p
    have hc : C X p.val ≤ X.card := card_filter_le _ _
    rw [intRhs,Nat.abs_cast]
    omega

theorem elimination_size (X V L : Finset G) :
    let u := integerState V L (C X)
    let w := Elim.bits (V \ L).card (X.card+2)
    u.den.natAbs.size ≤ w ∧ ∀ k i, (u.tab k i).natAbs.size ≤ w := by
  have hv := (Elim.reduce_spec (intDesign V L) (intRhs V L (C X)) _ (pivotOrder_all V L)).1
  obtain ⟨ha,hb⟩ := integer_bounds X V L
  simpa only [Fintype.card_coe] using (Elim.state_size hv (by omega : 1 ≤ X.card+2) ha hb)

end PhaseRecovery.LinearPool
#print axioms PhaseRecovery.Elim.state_size
#print axioms PhaseRecovery.Elim.raw_size
#print axioms PhaseRecovery.LinearPool.elimination_size
