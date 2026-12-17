import Pilot.PhaseRecovery.FourTest

open Real
noncomputable section
namespace PhaseRecovery.Laurent

def ThreeBound (t a w : ℝ) : Prop := ∀ x y : ℝ, |w+2*x*a+x^2+2*y| ≤ t*(1+x^2+y^2)

def OneBound (t a : ℝ) : Prop := ∀ x : ℝ, |a+2*x| ≤ t*(1+x^2)

theorem plastic_upper {θ : ℝ} (hθ : 1 < θ) (hr : θ^3 = θ+1) : θ < 13249/10000 := by
  by_contra! h
  have hh := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ θ^2+θ*(13249/10000)+(13249/10000)^2-1 by nlinarith)
  linarith only [hh,hr]

theorem first_interval {θ t a : ℝ} (hr : θ^3 = θ+1) (ht : t < θ) (h : OneBound t a) :
    |a| < θ + 1 - θ^2 := by
  have h5 : θ^5 = θ^2*(θ+1) := by rw [← hr]; ring
  have h3 := mul_lt_mul_of_pos_right ht (show 0 < 1+(θ^2-1)^2 by positivity)
  have hu := (abs_le.mp (h (θ^2-1))).2
  have hl := (abs_le.mp (h (-(θ^2-1)))).1
  rw [neg_sq] at hl
  exact abs_lt.mpr ⟨by linarith only [hl,h3,h5,hr],by linarith only [hu,h3,h5,hr]⟩

set_option maxHeartbeats 750000 in
theorem triple_impossible {θ t a b w r d : ℝ} (hθ : 1 < θ) (hr : θ^3 = θ+1) (ht : t < θ)
    (ha : ThreeBound t a w) (hb : ThreeBound t b r) (hs : OneBound t b)
    (hd : d^2=1) (h1 : a-b=d) (h2 : d*a ≤ w-r) : False := by
  have h4 : θ^4 = θ*(θ+1) := by rw [← hr]; ring
  have h5 : θ^5 = θ^2*(θ+1) := by rw [← hr]; ring
  have h3 := mul_pos (show 0 < 1+2*θ-2*(2-θ^2) by nlinarith)
    (sub_pos.mpr (show θ^2-θ < d*a by
      have hu : -(d*b) < θ + 1 - θ^2 := (le_abs_self (-(d*b))).trans_lt (by
        rw [abs_neg,abs_mul,show |d| = 1 by nlinarith [sq_abs d,abs_nonneg d],one_mul]
        exact first_interval hr ht hs)
      nlinarith only [hu,hd,show d*(a-b) = d*d by rw [h1]]))
  have hp := (abs_le.mp (ha (d*θ) (θ^2-1))).2
  have hm := (abs_le.mp (hb (d*(2-θ^2)) (-(θ^2-1)))).1
  simp only [mul_pow,neg_sq,hd,one_mul] at hp hm
  have hp' := hp.trans_lt (mul_lt_mul_of_pos_right ht (show 0 < 1+θ^2+(θ^2-1)^2 by positivity))
  have hm' := (neg_lt_neg (mul_lt_mul_of_pos_right ht
    (show 0 < 1+(2-θ^2)^2+(θ^2-1)^2 by positivity))).trans_le hm
  rw [show b = a-d by linarith only [h1]] at hm'
  have h6 := congrArg (fun z : ℝ => z*θ^2) hd
  dsimp only at h6
  linarith only [hp',hm',hr,h4,h5,hd,h6,h2,h3]

theorem three_certificate {θ t a b w r d : ℝ} (hθ : 1 < θ) (hr : θ^3 = θ+1)
    (ha : ThreeBound t a w) (hb : ThreeBound t b r) (hA : OneBound t a) (hB : OneBound t b)
    (hd : d^2=1) (h1 : a-b=d) (h2 : ∃ m : ℤ, w-r = d*b + (m:ℝ)) : θ ≤ t := by
  by_contra! ht
  obtain ⟨m,hm⟩ := h2
  by_cases h : 1 ≤ m
  · exact triple_impossible hθ hr ht ha hb hB hd h1 (by
      have hi : (1:ℝ) ≤ m := by exact_mod_cast h
      nlinarith only [hm,hi,hd,show d*(a-b)=d*d by rw [h1]])
  · exact triple_impossible hθ hr ht hb ha hA (d := -d) (by rw [neg_sq,hd])
      (by linarith only [h1]) (by
        have hi : (m:ℝ) ≤ 0 := by exact_mod_cast (show m ≤ 0 by omega)
        linarith only [hi,hm])

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.three_certificate
