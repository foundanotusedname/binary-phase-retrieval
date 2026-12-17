import Pilot.PhaseRecovery.MahlerLimit

open Filter MeasureTheory Finset AddCircle
open scoped Topology ComplexConjugate
noncomputable section
namespace PhaseRecovery.Laurent
open Torus Littlewood Outer

theorem wave_on (P : Poly) (S : Finset ℤ) (h : P.support ⊆ S) (t : T) :
    wave P t = ∑ j ∈ S, (P j:ℂ)*fourier j t := by
  refine sum_subset h (fun j _ hj => ?_)
  dsimp only
  rw [show P j = 0 from not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hj),Int.cast_zero,zero_mul]

theorem wave_rev (P : Poly) (t : T) : wave (rev P) t = conj (wave P t) := by
  have he : (rev P).support ⊆ P.support.image (fun j => -j) := by
    intro i hi
    rw [Finsupp.mem_support_iff,rev_apply] at hi
    exact mem_image.mpr ⟨-i,Finsupp.mem_support_iff.mpr hi,neg_neg _⟩
  rw [wave_on _ _ he,sum_image (by intro a _ b _ h; exact neg_injective h)]
  simp only [wave,poly,rev_apply,neg_neg,fourier_neg,map_sum,map_mul,map_intCast]

theorem trailing_le_mahler (P : Poly) {a : ℤ} (ha : a ∈ P.support) (ht : ∀ j ∈ P.support, a ≤ j) :
    |(P a:ℝ)| ≤ mahler P := by
  have h : -a ∈ (rev P).support := by simpa [Finsupp.mem_support_iff,rev_apply] using ha
  have h' : ∀ j ∈ (rev P).support, j ≤ -a := by
    intro j hj
    rw [Finsupp.mem_support_iff,rev_apply] at hj
    have := ht _ (Finsupp.mem_support_iff.mpr hj)
    omega
  simpa only [mahler,wave_rev,Complex.norm_conj,rev_apply,neg_neg] using leading_le_mahler (rev P) h h'

theorem wave_mono (i r : ℤ) (t : T) : wave (mono i r) t = (r:ℂ)*fourier i t := by
  have h : (mono i r).support ⊆ {i} := by
    intro j hj
    rw [Finsupp.mem_support_iff,mono_apply] at hj
    exact mem_singleton.mpr (by split at hj <;> simp_all)
  rw [wave_on _ _ h,sum_singleton,mono_apply,if_pos rfl]

theorem norm_flip (P : Poly) (i s : ℤ) (hs : |s| = 1) (t : T) :
    ‖wave (mono i s * rev P) t‖ = ‖wave P t‖ := by
  rw [wave_mul,wave_mono,wave_rev,norm_mul,norm_mul,Complex.norm_intCast,Complex.norm_conj,
    char_norm,show |(s:ℝ)| = 1 by exact_mod_cast hs,one_mul,one_mul]

theorem sign_cases {s : ℤ} (hs : |s| = 1) : s = 1 ∨ s = -1 := by
  rcases le_total 0 s with h|h
  · rw [abs_of_nonneg h] at hs
    exact Or.inl hs
  · rw [abs_of_nonpos h] at hs
    exact Or.inr (by omega)

theorem flip_ne (P : Poly) (hn : Nonreciprocal P) (i s : ℤ) (hs : |s| = 1) :
    P ≠ mono i s * rev P := by
  intro h
  have he : mono (-i) s * P = rev P := by
    conv_lhs => rw [h,← mul_assoc,mono_mul,neg_add_cancel,show s*s = 1 by rw [← sq,← sq_abs,hs,one_pow]]
    exact one_mul _
  apply hn
  refine ⟨-i,?_⟩
  rcases sign_cases hs with hp|hp
  · exact Or.inl (by rw [← he,hp])
  · right
    rw [← he,hp,show mono (-i) (-1) = -mono (-i) 1 by
      ext j
      change mono (-i) (-1) j = -(mono (-i) 1 j)
      by_cases h : -i = j <;> simp [mono_apply,h],neg_mul]

theorem unit_ends (P : Poly) (hn : Nonreciprocal P) (hu : mahler P < 2) :
    ∃ (b : ℤ) (Q : Poly), P b ≠ 0 ∧ |P b| = 1 ∧ Q b = P b ∧ P ≠ Q ∧
      (∀ j ∈ P.support, j ≤ b) ∧ (∀ j ∈ Q.support, j ≤ b) ∧ ∀ t, ‖wave Q t‖ = ‖wave P t‖ := by
  have hP : P ≠ 0 := by
    intro h
    apply hn
    subst P
    exact ⟨0,Or.inl (by simp [rev])⟩
  have h : P.support.Nonempty := Finsupp.support_nonempty_iff.mpr hP
  let a := P.support.min' h
  let b := P.support.max' h
  have ha : a ∈ P.support := min'_mem _ _
  have hb : b ∈ P.support := max'_mem _ _
  have la : ∀ j ∈ P.support, a ≤ j := fun _ hj => min'_le _ _ hj
  have ub : ∀ j ∈ P.support, j ≤ b := fun _ hj => le_max' _ _ hj
  have ha' := Finsupp.mem_support_iff.mp ha
  have hb' := Finsupp.mem_support_iff.mp hb
  have ha1 := int_abs_lower ha'
  have hb1 := int_abs_lower hb'
  have ea : |P a| < 2 := by exact_mod_cast (trailing_le_mahler P ha la).trans_lt hu
  have eb : |P b| < 2 := by exact_mod_cast (leading_le_mahler P hb ub).trans_lt hu
  have e : |P a*P b| = 1 := by rw [abs_mul,show |P a| = 1 by omega,show |P b| = 1 by omega,one_mul]
  refine ⟨b,mono (a+b) (P a*P b)*rev P,hb',by omega,?_,flip_ne P hn _ _ e,ub,?_,norm_flip _ _ _ e⟩
  · rw [mono,AddMonoidAlgebra.single_mul_apply,rev_apply,show -(-(a+b)+b) = a by omega]
    rcases sign_cases (show |P a| = 1 by omega) with h|h <;> simp [h]
  · intro j hj
    rw [Finsupp.mem_support_iff,mono,AddMonoidAlgebra.single_mul_apply,rev_apply] at hj
    have := la _ (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hj))
    omega

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.unit_ends
