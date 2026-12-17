import Pilot.PhaseRecovery.Cramer

/-! Fraction-free elimination with a changing square system. Initially each
row fixes one parameter. A pivot replaces such a row with an input equation.
The denominator is the signed determinant, and every column is integral. -/
open Matrix Finset
namespace PhaseRecovery.Elim
variable {ι κ : Type*} [DecidableEq ι] [Fintype ι]

structure State (ι κ : Type*) where
  sel : ι → Option κ
  den : ℤ
  tab : Option ι → ι → ℤ

def system (A : Matrix κ ι ℤ) (s : ι → Option κ) : Matrix ι ι ℤ :=
  Matrix.of fun i => (s i).elim (Pi.single i 1) (fun p => A p)

def source (b : κ → ℤ) (s : ι → Option κ) (k : Option ι) (i : ι) : ℤ :=
  (s i).elim (if k = some i then 1 else 0) (fun p => if k = none then b p else 0)

def Valid (A : Matrix κ ι ℤ) (b : κ → ℤ) (t : State ι κ) : Prop :=
  t.den ≠ 0 ∧ t.den = (system A t.sel).det ∧
    ∀ k, (system A t.sel) *ᵥ t.tab k = t.den • source b t.sel k

def initial (ι κ : Type*) [DecidableEq ι] : State ι κ :=
  ⟨fun _ => none,1,fun k i => if k = some i then 1 else 0⟩

theorem start (A : Matrix κ ι ℤ) (b : κ → ℤ) : Valid A b (initial ι κ) := by
  have h : system A (initial ι κ).sel = 1 := by
    ext i j
    simp [initial,system,Matrix.one_apply,Pi.single_apply,eq_comm]
  unfold Valid
  rw [h]
  simp [initial,source]
  intro k
  rfl

def res (A : Matrix κ ι ℤ) (b : κ → ℤ) (t : State ι κ) (p : κ) (k : Option ι) : ℤ :=
  A p ⬝ᵥ t.tab k - t.den * (if k = none then b p else 0)

def raw (A : Matrix κ ι ℤ) (b : κ → ℤ) (t : State ι κ) (p : κ) (j : ι) (k : Option ι) :=
  res A b t p (some j) • t.tab k - res A b t p k • t.tab (some j)

def advance (A : Matrix κ ι ℤ) (b : κ → ℤ) (t : State ι κ) (p : κ) (j : ι) : State ι κ :=
  ⟨Function.update t.sel j (some p),res A b t p (some j),
    fun k i => raw A b t p j k i / t.den⟩

theorem scaled_unique (M : Matrix ι ι ℤ) (d : ℤ) (hd : M.det ≠ 0) (x y : ι → ℤ)
    (h : M *ᵥ x = d • M.det • y) : x = d • M.cramer y := by
  have e := congrArg (fun v => M.adjugate *ᵥ v) h
  have hz : (M.det • (1 : Matrix ι ι ℤ)) *ᵥ x = M.det • x := by
    funext i
    simp [Matrix.mulVec,dotProduct,Matrix.one_apply,ite_mul]
  simp only [Matrix.mulVec_mulVec,Matrix.adjugate_mul,hz,
    Matrix.mulVec_smul,← Matrix.cramer_eq_adjugate_mulVec] at e
  funext i
  apply mul_left_cancel₀ hd
  have hi := congrFun e i
  simp only [Pi.smul_apply,smul_eq_mul] at hi ⊢
  exact hi.trans (mul_left_comm _ _ _)

theorem tab_cramer {A : Matrix κ ι ℤ} {b : κ → ℤ} {t : State ι κ} (h : Valid A b t)
    (k : Option ι) : t.tab k = (system A t.sel).cramer (source b t.sel k) := by
  have hd : (system A t.sel).det ≠ 0 := h.2.1 ▸ h.1
  have e := scaled_unique (system A t.sel) 1 hd (t.tab k) (source b t.sel k)
    (by rw [one_smul,← h.2.1,h.2.2])
  simpa only [one_smul] using e

theorem free_tab {A : Matrix κ ι ℤ} {b : κ → ℤ} {t : State ι κ}
    (h : Valid A b t) (j : ι) (hj : t.sel j = none) :
    t.tab (some j) = fun i => (system A t.sel).adjugate i j := by
  have he : source b t.sel (some j) = Pi.single j (1:ℤ) := by
    funext i
    by_cases e : i = j
    · subst i; simp [source,hj]
    · cases hi : t.sel i <;> simp [source,hi,Pi.single_apply,e,Ne.symm e]
  rw [tab_cramer h,he,Matrix.cramer_eq_adjugate_mulVec]
  simp [Matrix.mulVec,dotProduct,Pi.single_apply]
  rfl

theorem pivot_det {A : Matrix κ ι ℤ} {b : κ → ℤ} {t : State ι κ}
    (h : Valid A b t) (p : κ) (j : ι) (hj : t.sel j = none) :
    (advance A b t p j).den = (system A (advance A b t p j).sel).det := by
  let M := system A t.sel
  have hu : (system A (advance A b t p j).sel)ᵀ = Mᵀ.updateCol j (A p) := by
    ext i l
    by_cases he : l = j
    · subst l; simp [system,advance]
    · simp [M,system,advance,Matrix.updateCol_apply,he,Ne.symm he]
  rw [← Matrix.det_transpose (system A (advance A b t p j).sel),hu,← Matrix.cramer_apply,
    Matrix.cramer_eq_adjugate_mulVec,← Matrix.adjugate_transpose]
  simp only [advance,res,free_tab h j hj,reduceCtorEq,if_false,mul_zero,sub_zero]
  exact dotProduct_comm _ _

theorem raw_eq {A : Matrix κ ι ℤ} {b : κ → ℤ} {t : State ι κ}
    (h : Valid A b t) (p : κ) (j : ι) (k : Option ι) :
    let u := advance A b t p j
    (system A u.sel) *ᵥ raw A b t p j k = t.den • u.den • source b u.sel k := by
  dsimp only
  funext i
  rw [raw,Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul]
  by_cases he : i = j
  · subst i
    cases k <;> simp [Matrix.mulVec,system,advance,res,source] <;> ring
  · have hr : system A (advance A b t p j).sel i = system A t.sel i := by
      funext a
      simp [system,advance,he]
    have hs : source b (advance A b t p j).sel k i = source b t.sel k i := by
      simp [source,advance,he]
    have hz : source b t.sel (some j) i = 0 := by
      cases hi : t.sel i <;> simp [source,hi,Ne.symm he]
    have hm (l : Option ι) : (system A (advance A b t p j).sel *ᵥ t.tab l) i =
        t.den * source b t.sel l i := by
      change system A (advance A b t p j).sel i ⬝ᵥ t.tab l = _
      rw [hr]
      exact congrFun (h.2.2 l) i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hm,hs,hz]
    dsimp [advance]
    ring

theorem exact_step {A : Matrix κ ι ℤ} {b : κ → ℤ} {t : State ι κ}
    (h : Valid A b t) (p : κ) (j : ι) (hj : t.sel j = none)
    (hn : res A b t p (some j) ≠ 0) (k : Option ι) :
    let u := advance A b t p j
    raw A b t p j k = t.den • (system A u.sel).cramer (source b u.sel k) := by
  have hd := pivot_det h p j hj
  exact scaled_unique _ _ (hd ▸ hn) _ _ (by rw [← hd]; exact raw_eq h p j k)

theorem valid_step {A : Matrix κ ι ℤ} {b : κ → ℤ} {t : State ι κ}
    (h : Valid A b t) (p : κ) (j : ι) (hj : t.sel j = none)
    (hn : res A b t p (some j) ≠ 0) : Valid A b (advance A b t p j) := by
  let u := advance A b t p j
  have hd := pivot_det h p j hj
  refine ⟨hn,hd,fun k => ?_⟩
  have e : u.tab k = (system A u.sel).cramer (source b u.sel k) := by
    funext i
    change raw A b t p j k i / t.den = _
    rw [exact_step h p j hj hn k,Pi.smul_apply,smul_eq_mul,Int.mul_ediv_cancel_left _ h.1]
  rw [e,Matrix.mulVec_cramer,← hd]

end PhaseRecovery.Elim
#print axioms PhaseRecovery.Elim.exact_step
#print axioms PhaseRecovery.Elim.valid_step
