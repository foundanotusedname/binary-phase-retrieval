import Pilot.PhaseRecovery.CutSpectrum

open Matrix Finset
open scoped Kronecker
namespace PhaseRecovery.Cut
variable {ι κ α β γ δ : Type*} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

omit [Fintype ι] in
theorem rank_sum (A B : Matrix ι κ ℝ) : (A+B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add,← Submodule.finrank_sup_add_finrank_inf_eq]
  refine le_trans (Submodule.finrank_mono ?_) (Nat.le_add_right _ _)
  rintro _ ⟨x,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,rfl⟩

def Approx (T : Matrix ι ι ℝ) (k : ℕ) (e : ℝ) : Prop :=
  ∃ L : Matrix ι ι ℝ, L.rank ≤ k ∧
    ∀ Q : Matrix ι ι ℝ, Qᵀ = Q → Q*Q = Q → |(Q*(T-L)).trace| ≤ e

theorem add_approx {A B : Matrix ι ι ℝ} {k l : ℕ} {e f : ℝ}
    (ha : Approx A k e) (hb : Approx B l f) : Approx (A+B) (k+l) (e+f) := by
  obtain ⟨L,hl,hle⟩ := ha
  obtain ⟨M,hm,hme⟩ := hb
  refine ⟨L+M,(rank_sum L M).trans (Nat.add_le_add hl hm),fun Q hq hp => ?_⟩
  rw [add_sub_add_comm,Matrix.mul_add,Matrix.trace_add]
  exact (abs_add_le _ _).trans (add_le_add (hle Q hq hp) (hme Q hq hp))

theorem trace_approx {T : Matrix ι ι ℝ} {k : ℕ} {e : ℝ} (h : Approx T k e) :
    |T.trace| ≤ Real.sqrt k * Real.sqrt (frobSq T) + e := by
  classical
  obtain ⟨L,hl,hle⟩ := h
  obtain ⟨P,hs,hp,ht,hz⟩ := column_projection L
  have hq : (1-P)*(1-P) = 1-P := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,hp,sub_self,sub_zero]
  have hu := hle (1-P) (by rw [Matrix.transpose_sub,Matrix.transpose_one,hs]) hq
  rw [Matrix.mul_sub,hz,sub_zero] at hu
  have he : T.trace = (P*T).trace + ((1-P)*T).trace := by
    rw [← Matrix.trace_add,← Matrix.add_mul,add_sub_cancel,Matrix.one_mul]
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add ((trace_project T P hs hp).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (ht.trans (by exact_mod_cast hl)))
      (Real.sqrt_nonneg _))) hu)

theorem triple_approx (A : Matrix ι α ℝ) (R : Matrix α β ℝ) (B : Matrix β ι ℝ)
    (r : ℕ) (hr : 0 < r) (e : ℝ) (he : 0 ≤ e)
    (hb : frobSq A * frobSq R * frobSq B ≤ e^2) :
    Approx (A*R*B) r (e / Real.sqrt r) := by
  classical
  obtain ⟨L,Y,hry,hl,hop⟩ := truncate R r hr
  refine ⟨A*L*B,(Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hl),
    fun Q hs hp => ?_⟩
  rw [hry,Matrix.mul_add,Matrix.add_mul,add_sub_cancel_left]
  have hpos : (0:ℝ) < r := by exact_mod_cast hr
  have h := residual_sq A Y B Q hs hp (frobSq R / r) (div_nonneg (frob_nonneg R) hpos.le) hop
  rw [← Real.sqrt_sq_eq_abs,← Real.sqrt_sq (div_nonneg he (Real.sqrt_nonneg _)),div_pow,
    Real.sq_sqrt hpos.le]
  apply Real.sqrt_le_sqrt
  refine h.trans ?_
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm (frobSq R)]
  exact div_le_div_of_nonneg_right hb hpos.le

theorem total_rows (A : Matrix ι α ℝ) {b : ℝ} (h : ∀ i, rowSq A i ≤ b) :
    frobSq A ≤ Fintype.card ι * b := by
  simpa [frobSq] using sum_le_sum (s := univ) (fun i _ => h i)

omit [Fintype ι] in
theorem row_nonneg (A : Matrix ι α ℝ) (i : ι) : 0 ≤ rowSq A i :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem pair_approx (A : Matrix ι α ℝ) (R : Matrix α β ℝ) (B : Matrix β ι ℝ)
    (D : Matrix ι γ ℝ) (S : Matrix γ δ ℝ) (E : Matrix δ ι ℝ)
    {a b d e u v : ℝ} (ha : ∀ i, rowSq A i ≤ a) (hb : ∀ i, rowSq Bᵀ i ≤ b)
    (hd : ∀ i, rowSq D i ≤ d) (he : ∀ i, rowSq Eᵀ i ≤ e)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hR : a*frobSq R*b ≤ u^2) (hS : d*frobSq S*e ≤ v^2)
    (r : ℕ) (hr : 0 < r) :
    Approx (leftPair A Eᵀ * (R ⊗ₖ Sᵀ) * rightPair B Dᵀ) r
      (Fintype.card ι * (u*v) / Real.sqrt r) := by
  have h1 : frobSq (leftPair A Eᵀ) ≤ Fintype.card ι * (a*e) := by
    apply total_rows
    intro i
    rw [left_tensor]
    exact mul_le_mul (ha i) (he i) (row_nonneg _ _) ((row_nonneg _ _).trans (ha i))
  have h2 : frobSq (rightPair B Dᵀ) ≤ Fintype.card ι * (b*d) := by
    rw [← transpose_frob]
    apply total_rows
    intro i
    rw [right_tensor,Matrix.transpose_transpose]
    exact mul_le_mul (hb i) (hd i) (row_nonneg _ _) ((row_nonneg _ _).trans (hb i))
  refine triple_approx _ _ _ r hr _ (by positivity) ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h1 (frob_nonneg _)) h2 (frob_nonneg _)
    (mul_nonneg ((frob_nonneg _).trans h1) (frob_nonneg _))).trans ?_
  rw [frob_tensor,transpose_frob]
  rcases isEmpty_or_nonempty ι with h|⟨i⟩
  · simp [Fintype.card_eq_zero_iff.mpr h]
  obtain ⟨i⟩ := i
  have h3 : 0 ≤ d*frobSq S*e := by
      exact mul_nonneg (mul_nonneg ((row_nonneg _ _).trans (hd i)) (frob_nonneg _))
        ((row_nonneg _ _).trans (he i))
  calc
    _ = (Fintype.card ι : ℝ)^2 * ((a*frobSq R*b)*(d*frobSq S*e)) := by ring
    _ ≤ (Fintype.card ι : ℝ)^2 * (u^2*v^2) := mul_le_mul_of_nonneg_left
      (mul_le_mul hR hS h3 (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

theorem trace_four (A : Matrix ι α ℝ) (R : Matrix α β ℝ) (B : Matrix β ι ℝ)
    (D : Matrix ι γ ℝ) (S : Matrix γ δ ℝ) (E : Matrix δ ι ℝ)
    {a b d e u v : ℝ} (ha : ∀ i, rowSq A i ≤ a) (hb : ∀ i, rowSq Bᵀ i ≤ b)
    (hd : ∀ i, rowSq D i ≤ d) (he : ∀ i, rowSq Eᵀ i ≤ e)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hR : a*frobSq R*b ≤ u^2) (hS : d*frobSq S*e ≤ v^2)
    (r : ℕ) (hr : 0 < r) :
    let T := A*R*B + D*S*E
    let P := T ⊙ Tᵀ
    |P.trace| ≤ 2*Real.sqrt r*Real.sqrt (frobSq P) + Fintype.card ι * (u+v)^2 / Real.sqrt r := by
  dsimp only
  have h := add_approx (add_approx (pair_approx A R B A R B ha hb ha hb hu hu hR hR r hr)
    (pair_approx A R B D S E ha hb hd he hu hv hR hS r hr))
    (add_approx (pair_approx D S E A R B hd he ha hb hv hu hS hR r hr)
      (pair_approx D S E D S E hd he hd he hv hv hS hS r hr))
  have hs : Real.sqrt ((↑(r+r+(r+r)) : ℝ)) = 2*Real.sqrt r := by
    rw [show ((↑(r+r+(r+r)) : ℝ)) = 4*(r:ℝ) by push_cast; ring,
      Real.sqrt_mul (by norm_num),show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  rw [tensor_four]
  refine (trace_approx h).trans ?_
  rw [hs]
  exact le_of_eq (by ring)

theorem trace_two (A D : Matrix ι α ℝ) (R : Matrix α β ℝ) (B : Matrix β ι ℝ)
    {h g b l : ℝ} (hh : 0 ≤ h) (hg : 0 ≤ g) (hb : 0 ≤ b) (hl : 0 ≤ l)
    (ha : ∀ i, rowSq A i ≤ h^2) (hd : ∀ i, rowSq D i ≤ g^2)
    (hc : ∀ i, rowSq Bᵀ i ≤ b) (hR : frobSq R ≤ l*(h+g)^2)
    (r : ℕ) (hr : 0 < r) :
    let T := A*R*B + (D*R*B)ᵀ
    let P := T ⊙ Tᵀ
    |P.trace| ≤ 2*Real.sqrt r*Real.sqrt (frobSq P) +
      Fintype.card ι * (b*l*(h+g)^4) / Real.sqrt r := by
  let t := Real.sqrt (b*l)*(h+g)
  have ht : 0 ≤ t := by unfold t; positivity
  have he : t^2 = b*l*(h+g)^2 := by unfold t; rw [mul_pow,Real.sq_sqrt (by positivity)]
  have h1 : h^2*frobSq R*b ≤ (h*t)^2 := by
    rw [mul_pow,he]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (sq_nonneg h)) hb).trans_eq
      (by ring)
  have h2 : b*frobSq Rᵀ*g^2 ≤ (g*t)^2 := by
    rw [mul_pow,he,transpose_frob]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hb) (sq_nonneg g)).trans_eq
      (by ring)
  have h3 := trace_four A R B Bᵀ Rᵀ Dᵀ ha hc hc (by simpa using hd)
    (mul_nonneg hh ht) (mul_nonneg hg ht) h1 h2 r hr
  have h4 : (h*t+g*t)^2 = b*l*(h+g)^4 := by rw [← add_mul,mul_pow,he]; ring
  dsimp only at h3 ⊢
  rw [h4,Matrix.mul_assoc Bᵀ,← Matrix.transpose_mul,← Matrix.transpose_mul] at h3
  exact h3

end PhaseRecovery.Cut
#print axioms PhaseRecovery.Cut.trace_approx
#print axioms PhaseRecovery.Cut.pair_approx
#print axioms PhaseRecovery.Cut.trace_four
#print axioms PhaseRecovery.Cut.trace_two

