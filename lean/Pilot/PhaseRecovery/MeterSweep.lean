import Pilot.PhaseRecovery.EliminationBits

/-! The bit charge of a materialized sweep. Search inspects a prefix of the
ordered row/column pairs. Each table entry is evaluated once per pivot.
Charge for multiplication, subtraction and exact division is the square
of the signed precision. This includes recomputing both residuals for
each individual numerator, without memoization. -/
open Matrix Finset
namespace PhaseRecovery.Elim
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

def probes {α : Type*} (test : α → Bool) : List α → ℕ
  | [] => 0
  | x :: xs => if test x then 1 else probes test xs + 1

theorem probes_le {α : Type*} (test : α → Bool) (xs : List α) : probes test xs ≤ xs.length := by
  induction xs with
  | nil => simp [probes]
  | cons x xs ih => simp only [probes,List.length_cons]; split <;> omega

/-- One product and accumulation per term, and one product and subtraction
for the right hand side. -/
def rowOps (n : ℕ) := 2*n+2

def pivotOps (n : ℕ) := rowOps n + n + n*(n+1)*(2*rowOps n+4)

def metered (A : Matrix κ ι ℤ) (b : κ → ℤ) (order : List (κ × ι)) :
    ℕ → State ι κ → State ι κ × ℕ
  | 0,t => (t,0)
  | fuel+1,t =>
    let charge := probes (good A b t) order * (rowOps (Fintype.card ι) + 3)
    match order.find? (good A b t) with
    | none => (t,charge)
    | some z =>
      let u := metered A b order fuel (advance A b t z.1 z.2)
      (u.1,charge + pivotOps (Fintype.card ι) + u.2)

theorem metered_eq (A : Matrix κ ι ℤ) (b : κ → ℤ) (order : List (κ × ι)) (fuel : ℕ)
    (t : State ι κ) : (metered A b order fuel t).1 = sweep A b order fuel t := by
  induction fuel generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [metered,sweep]
    dsimp only
    cases hp : order.find? (good A b t) <;> simp [ih]

theorem metered_bound (A : Matrix κ ι ℤ) (b : κ → ℤ) (order : List (κ × ι)) (fuel : ℕ)
    (t : State ι κ) : (metered A b order fuel t).2 ≤
    fuel * (order.length * (rowOps (Fintype.card ι)+3) + pivotOps (Fintype.card ι)) := by
  induction fuel generalizing t with
  | zero => simp [metered]
  | succ n ih =>
    rw [metered,Nat.succ_mul]
    dsimp only
    have h := Nat.mul_le_mul_right (rowOps (Fintype.card ι)+3) (probes_le (good A b t) order)
    split
    · exact h.trans ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))
    · rename_i z hz
      exact (Nat.add_le_add (Nat.add_le_add_right h _) (ih (advance A b t z.1 z.2))).trans_eq
        (Nat.add_comm _ _)

omit [DecidableEq κ] in
/-- All operands in a single materialized step lie within one common precision,
including every partial sum regardless of addition order. -/
def Fits (n B : ℕ) (z : ℤ) : Prop := |z| < (2:ℤ)^precision n B

theorem operands {A : Matrix κ ι ℤ} {b : κ → ℤ} {t : State ι κ} (h : Valid A b t)
    {B : ℕ} (hb : 1 ≤ B) (ha : ∀ p i, |A p i| ≤ (B:ℤ)) (hc : ∀ p, |b p| ≤ (B:ℤ)) :
    let n := Fintype.card ι
    Fits n B t.den ∧ (∀ k i, Fits n B (t.tab k i)) ∧
    ∀ p k, Fits n B (res A b t p k) ∧ Fits n B (t.den * b p) ∧
    (∀ S : Finset ι, Fits n B (∑ i ∈ S, A p i * t.tab k i)) ∧
    (∀ l i, Fits n B (res A b t p k * t.tab l i)) ∧
    (∀ j i, Fits n B (raw A b t p j k i)) := by
  let n := Fintype.card ι
  let D := radix n B
  let R := rowLimit n B
  have hd : 1 ≤ D := by unfold D radix; exact one_le_pow₀ (by norm_num)
  have hB : 1 ≤ (B:ℤ) := by omega
  have hdB : D ≤ (B:ℤ)*D := le_mul_of_one_le_left (by omega) hB
  have hr : R = (n:ℤ)*B*D + B*D := by unfold R rowLimit D; ring
  have hpos : 0 ≤ (n:ℤ)*B*D := by positivity
  have hm : R ≤ R*D := le_mul_of_one_le_right (by omega) hd
  have fit (a : ℤ) (e : |a| ≤ 2*(R*D)) : Fits n B a := lt_of_le_of_lt e (cap_bits n B)
  have hh := state_size h hb ha hc
  have he : |t.den| ≤ D := width_of_size hh.1
  refine ⟨fit _ (by omega),fun k i => fit _ ?_,fun p k => ?_⟩
  · have : |t.tab k i| ≤ D := width_of_size (hh.2 k i)
    omega
  have hres : |res A b t p k| ≤ R := res_limit h hb ha hc p k
  refine ⟨fit _ (by omega),fit _ ?_,fun S => fit _ ?_,fun l i => fit _ ?_,fun j i => fit _ ?_⟩
  · rw [abs_mul,mul_comm]
    have e := mul_le_mul (hc p) he (abs_nonneg _) (by positivity)
    omega
  · have e : |∑ i ∈ S, A p i * t.tab k i| ≤ (n:ℤ)*B*D := partial_dot h hb ha hc p k S
    omega
  · exact (update_product h hb ha hc p k l i).trans (show R*D ≤ 2*(R*D) by omega)
  · rw [raw,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,two_mul]
    exact (abs_sub _ _).trans (add_le_add (update_product h hb ha hc p _ _ i)
      (update_product h hb ha hc p _ _ i))

def sweepCharge (A : Matrix κ ι ℤ) (b : κ → ℤ) (order : List (κ × ι)) (B : ℕ) :=
  (metered A b order (Fintype.card ι) (initial ι κ)).2 * (precision (Fintype.card ι) B + 1)^2

theorem sweep_charge_le (A : Matrix κ ι ℤ) (b : κ → ℤ) (order : List (κ × ι)) (B : ℕ) :
    let n := Fintype.card ι
    sweepCharge A b order B ≤ n * (order.length * (rowOps n+3) + pivotOps n) * (4*(n+B+2)^2+1)^2 := by
  exact Nat.mul_le_mul (metered_bound A b order _ _) (Nat.pow_le_pow_left
    (Nat.add_le_add_right (precision_bound _ _) 1) 2)

end PhaseRecovery.Elim
#print axioms PhaseRecovery.Elim.metered_eq
#print axioms PhaseRecovery.Elim.operands
#print axioms PhaseRecovery.Elim.sweep_charge_le
