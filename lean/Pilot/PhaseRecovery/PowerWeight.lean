import Pilot.PhaseRecovery.Laurent

open Finset
noncomputable section
namespace PhaseRecovery.Laurent

def pairCount (r : ℝ) := r*(r+1)/2

def tripleCount (r : ℝ) := r*(r+1)*(r+2)/6

def charge (c r : ℝ) := r+c*(tripleCount r-r)

theorem mass_link {w v : ℤ → ℝ} {c : ℝ} (hz : w 0 = 0) (n : ℕ)
    (h : ∀ x, w (↑n*x) ≤ c*v x) (P : Poly) : mass w ((n:Poly)*P) ≤ c*mass v P := by
  have hs : ((n:Poly)*P).support ⊆ P.support := by
    intro i hi
    rw [Finsupp.mem_support_iff] at hi ⊢
    rw [nat_apply] at hi
    exact right_ne_zero_of_mul hi
  rw [mass_on hz hs,mass,mul_sum]
  exact sum_le_sum fun i _ => by rw [nat_apply]; exact h _

theorem weight_insert {w : ℤ → ℝ} (hz : w 0 = 0) (ha : ∀ x y, w (x+y) ≤ w x+w y)
    (P : Poly) (S : Finset ℤ) : mass w (∑ i ∈ S, mono i (P i)) ≤ ∑ i ∈ S, w (P i) := by
  induction S using Finset.induction_on with
  | empty => simp [mass_zero]
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (mass_add hz ha _ _).trans (add_le_add (mass_mono hz _ _).le ih)

theorem square_weight {w v b : ℤ → ℝ} {c : ℝ}
    (hz : w 0 = 0) (ha : ∀ x y, w (x+y) ≤ w x+w y) (hc : 0 ≤ c)
    (hv : v 0 = 0) (hv0 : ∀ x, 0 ≤ v x) (hva : ∀ x y, v (x+y) ≤ v x+v y)
    (hvm : ∀ x y, v (x*y) ≤ v x*v y) (hb : ∀ x, v x ≤ b x)
    (h2 : ∀ x, w (2*x) ≤ c*v x) (h1 : ∀ x, w (x^2) ≤ b x)
    (ht : ∀ x, b x = 0 ∨ b x = 1) (P : Poly) (S : Finset ℤ) :
    let r := ∑ i ∈ S, b (P i)
    mass w ((∑ i ∈ S, mono i (P i))^2) ≤ r+c*(pairCount r-r) := by
  induction S using Finset.induction_on with
  | empty => simp [mass_zero,pairCount]
  | @insert i S hi ih =>
    let B := mono i (P i)
    let A := ∑ i ∈ S, mono i (P i)
    let r := ∑ i ∈ S, b (P i)
    have hb1 : mass v B ≤ b (P i) := (mass_mono hv i (P i)).trans_le (hb _)
    have ha1 : mass v A ≤ r := (weight_insert hv hva P S).trans (sum_le_sum fun _ _ => hb _)
    have hB : mass w (B^2) ≤ b (P i) := by
      unfold B; rw [mono_pow,mass_mono hz]; exact h1 _
    have hBA : mass w (2*(B*A)) ≤ c*(b (P i)*r) := by
      refine (mass_link hz 2 (by simpa using h2) (B*A)).trans ?_
      exact mul_le_mul_of_nonneg_left ((mass_mul hv hv0 hva hvm _ _).trans
        (mul_le_mul hb1 ha1 (mass_nonneg hv0 A) ((hv0 _).trans (hb _)))) hc
    dsimp only at ih ⊢
    rw [sum_insert hi,sum_insert hi,add_sq,mul_assoc (2:Poly)]
    refine (mass_add hz ha _ _).trans (le_trans (add_le_add
      ((mass_add hz ha _ _).trans (add_le_add hB hBA)) ih) ?_)
    change b (P i)+c*(b (P i)*r)+(r+c*(pairCount r-r)) ≤
      b (P i)+r+c*(pairCount (b (P i)+r)-(b (P i)+r))
    unfold pairCount
    rcases ht (P i) with e|e <;> rw [e] <;> exact le_of_eq (by ring)

theorem cube_weight {w v b : ℤ → ℝ} {c : ℝ}
    (hz : w 0 = 0) (ha : ∀ x y, w (x+y) ≤ w x+w y) (hc : 0 ≤ c)
    (hv : v 0 = 0) (hv0 : ∀ x, 0 ≤ v x) (hva : ∀ x y, v (x+y) ≤ v x+v y)
    (hvm : ∀ x y, v (x*y) ≤ v x*v y) (hb : ∀ x, v x ≤ b x)
    (h2 : v 2 ≤ 1) (h3 : ∀ x, w (3*x) ≤ c*v x) (h1 : ∀ x, w (x^3) ≤ b x)
    (ht : ∀ x, b x = 0 ∨ b x = 1) (P : Poly) (S : Finset ℤ) :
    mass w ((∑ i ∈ S, mono i (P i))^3) ≤ charge c (∑ i ∈ S, b (P i)) := by
  have hv2 (x : ℤ) : v (2*x) ≤ 1*v x := (hvm _ _).trans (mul_le_mul_of_nonneg_right h2 (hv0 _))
  have hb2 (x : ℤ) : v (x^2) ≤ b x := by
    rw [sq]
    refine (hvm _ _).trans ((mul_le_mul (hb x) (hb x) (hv0 _) ((hv0 _).trans (hb _))).trans ?_)
    rcases ht x with h|h <;> rw [h] <;> norm_num
  induction S using Finset.induction_on with
  | empty => simp [mass_zero,charge,tripleCount]
  | @insert i S hi ih =>
    let B := mono i (P i)
    let A := ∑ i ∈ S, mono i (P i)
    let r := ∑ i ∈ S, b (P i)
    have hA1 : mass v A ≤ r := (weight_insert hv hva P S).trans (sum_le_sum fun _ _ => hb _)
    have hA2 : mass v (A^2) ≤ pairCount r := by
      have h := square_weight hv hva (by norm_num : (0:ℝ) ≤ 1) hv hv0 hva hvm hb hv2 hb2 ht P S
      dsimp only at h
      simpa only [one_mul,add_sub_cancel] using h
    have hB1 : mass v B ≤ b (P i) := (mass_mono hv i (P i)).trans_le (hb _)
    have hB2 : mass v (B^2) ≤ b (P i) := by unfold B; rw [mono_pow,mass_mono hv]; exact hb2 _
    have hB3 : mass w (B^3) ≤ b (P i) := by unfold B; rw [mono_pow,mass_mono hz]; exact h1 _
    have hcross : mass w (3*(B^2*A+B*A^2)) ≤ c*(b (P i)*r+b (P i)*pairCount r) := by
      refine (mass_link hz 3 (by simpa using h3) (B^2*A+B*A^2)).trans ?_
      apply mul_le_mul_of_nonneg_left _ hc
      refine (mass_add hv hva _ _).trans (add_le_add ?_ ?_)
      · exact (mass_mul hv hv0 hva hvm _ _).trans (mul_le_mul hB2 hA1 (mass_nonneg hv0 A)
          ((hv0 _).trans (hb _)))
      · exact (mass_mul hv hv0 hva hvm _ _).trans (mul_le_mul hB1 hA2 (mass_nonneg hv0 _)
          ((hv0 _).trans (hb _)))
    rw [sum_insert hi,sum_insert hi]
    change mass w ((B+A)^3) ≤ charge c (b (P i)+r)
    rw [show (B+A)^3 = B^3+3*(B^2*A+B*A^2)+A^3 by ring]
    refine (mass_add hz ha _ _).trans (le_trans (add_le_add
      ((mass_add hz ha _ _).trans (add_le_add hB3 hcross)) ih) ?_)
    change b (P i)+c*(b (P i)*r+b (P i)*pairCount r)+charge c r ≤ charge c (b (P i)+r)
    unfold charge pairCount tripleCount
    rcases ht (P i) with h|h <;> rw [h] <;> exact le_of_eq (by ring)

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.square_weight
#print axioms PhaseRecovery.Laurent.cube_weight
