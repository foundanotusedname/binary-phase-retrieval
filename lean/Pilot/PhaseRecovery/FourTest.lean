import Pilot.PhaseRecovery.SquareTest

open Filter MeasureTheory AddCircle Finset Real
noncomputable section
namespace PhaseRecovery.Laurent
open Torus Littlewood Outer

def test4 (k l : ℤ) (x y z : ℝ) (i : ℤ) :=
  if i=0 then 1 else if i = -l then x else if i = -k then y else z

set_option maxHeartbeats 1200000 in
theorem four_test (P Q : Poly) (he : ∀ t, ‖wave Q t‖ = ‖wave P t‖)
    {b : ℤ} (hb : |P b| = 1) (hq : Q b = P b) (hu : ∀ i ∈ Q.support, i ≤ b)
    {δ : ℝ} (hδ : 0 < δ) {k l : ℤ} (hl : 0 < l) (hk : l < k) (x y z : ℝ) :
    let A := headCoeff P δ b Q
    |A (k+l) + 2*x*A k + 2*y*A l + 2*z + x^2*A (k-l) + 2*x*y| ≤
      √(smoothMass P δ)*(1+x^2+y^2+z^2) := by
  intro A
  have h := square_test P Q he hb hδ (k+l) {0,-l,-k,-(k+l)} (test4 k l x y z)
  have h0 : (0:ℤ) ∉ ({-l,-k,-(k+l)} : Finset ℤ) := by simp only [mem_insert,mem_singleton]; omega
  have hl' : -l ∉ ({-k,-(k+l)} : Finset ℤ) := by simp only [mem_insert,mem_singleton]; omega
  simp only [sum_insert h0,sum_insert hl',sum_pair (by omega : -k ≠ -(k+l)),test4,if_pos rfl,if_true,
    if_neg (by omega : -l ≠ 0),if_neg (by omega : -k ≠ 0),if_neg (by omega : -k ≠ -l),
    if_neg (by omega : -(k+l) ≠ 0),if_neg (by omega : -(k+l) ≠ -l),if_neg (by omega : -(k+l) ≠ -k),
    add_zero,zero_add,add_neg_cancel,show k+l + -l = k by omega,show k+l + -k = l by omega,
    show k + -(k+l) = -l by omega,show l + -(k+l) = -k by omega,show k + -l = k-l by omega,
    head_top P Q δ hb hq hu,head_neg P Q δ hu (by omega : -k < 0),
    head_neg P Q δ hu (by omega : -l < 0),head_neg P Q δ hu (by omega : l + -k < 0),
    head_neg P Q δ hu (by omega : -(k+l) < 0)] at h
  unfold A
  convert h using 1 <;> ring_nf

/-- A bound involving four frequencies, in the case when the second discrepancy is early. -/
def FourBound (t a u v w : ℝ) : Prop := ∀ x y z : ℝ,
  |w+2*x*a+2*y*u+2*z+x^2*v+2*x*y| ≤ t*(1+x^2+y^2+z^2)

theorem signed_le {s x y : ℝ} (hs : s^2=1) (h : |x| ≤ y) : s*x ≤ y := by
  have h' : |s| = 1 := by nlinarith [sq_abs s,abs_nonneg s]
  exact (le_abs_self _).trans (by rw [abs_mul,h',one_mul]; exact h)

set_option maxHeartbeats 700000 in
theorem four_diff {t a b u v w r d e : ℝ} (ha : FourBound t a u v w) (hb : FourBound t b u v r)
    (hd : d^2=1) (he : e^2=1) (h1 : a-b=d)
    (x y z : ℝ) :
    |1+2*x+4*z+4*x*y+(1+4*y)*(e*d*u) + (e*(w-r-d*u)-1)| ≤ 2*t*(1+x^2+y^2+z^2) := by
  have h := ha (e*d*x) (d*y) (e*z)
  have g := hb (e*d*x) (-(d*y)) (-(e*z))
  simp only [mul_pow,neg_sq,hd,he,one_mul] at h g
  have heq : e*(w+2*(e*d*x)*a+2*(d*y)*u+2*(e*z)+x^2*v+2*(e*d*x)*(d*y) -
      (r+2*(e*d*x)*b+2*(-(d*y))*u+2*(-(e*z))+x^2*v+2*(e*d*x)*(-(d*y)))) =
      1+2*x+4*z+4*x*y+(1+4*y)*(e*d*u) + (e*(w-r-d*u)-1) := by
    rw [show a = d+b by linarith]
    ring_nf
    simp only [hd,he]
    ring
  rw [← heq,abs_mul,show |e| = 1 by nlinarith [sq_abs e,abs_nonneg e],one_mul]
  have hl := (abs_le.mp h).1
  have hu := (abs_le.mp h).2
  have gl := (abs_le.mp g).1
  have gu := (abs_le.mp g).2
  exact abs_le.mpr ⟨by linarith only [hl,gu],by linarith only [hu,gl]⟩

set_option maxHeartbeats 1200000 in
theorem four_certificate {t a b u v w r d e : ℝ} (ha : FourBound t a u v w) (hb : FourBound t b u v r)
    (hd : d^2=1) (he : e^2=1) (h1 : a-b=d) (h2 : 1 ≤ e*(w-r-d*u)) :
    13249/10000 ≤ t := by
  have hp := (abs_le.mp (four_diff ha hb hd he h1 (514/1000) (181/1000) (755/1000))).2
  have hm := (abs_le.mp (four_diff ha hb hd he h1 (-124/100) (1143/1000) (-755/1000))).1
  linarith only [hp,hm,h2]

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.four_test
#print axioms PhaseRecovery.Laurent.four_certificate
