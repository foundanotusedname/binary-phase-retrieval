import Pilot.PhaseRecovery.SparseReduction
import Pilot.PhaseRecovery.AllSizes

open Real Finset
namespace PhaseRecovery.Lattice
open LinearPool

def promise (n _e m : ℕ) : Prop :=
  (m:ℝ) ≤ (n:ℝ)^(5/2:ℝ)*max (1/256:ℝ) (1/10000*√(Real.log n))

theorem promise_scale {n e m : ℕ} (hn : 0 < n) (h : promise n e m) :
    (m:ℝ) ≤ 1*(n:ℝ)^(5/2:ℝ)*√(Real.log n) := by
  unfold promise at h
  by_cases he : n = 1
  · subst n
    have hm : (m:ℝ) < 1 := h.trans_lt (by norm_num)
    have hz : m < 1 := by exact_mod_cast hm
    simp [show m=0 by omega]
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hl : (1:ℝ)/2 ≤ Real.log n := by
    have hi := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)⁻¹ by positivity)
    rw [Real.log_inv] at hi
    have hu : (n:ℝ)⁻¹ ≤ 1/2 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h2
    linarith
  have hr : (1:ℝ)/256 ≤ √(Real.log n) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ Real.log n by linarith),Real.sqrt_nonneg (Real.log n)]
  rw [one_mul]
  exact h.trans (mul_le_mul_of_nonneg_left (max_le hr (by linarith)) (by positivity))

def chooseOutput (D : Finset (Finset ℤ)) : Finset ℤ :=
  let lists := D.image fun Y => Y.sort (· ≤ ·)
  if h : lists.Nonempty then (lists.min' h).toFinset else ∅

theorem chooseOutput_mem (D : Finset (Finset ℤ)) (h : D.Nonempty) : chooseOutput D ∈ D := by
  let L := D.image fun Y => Y.sort (· ≤ ·)
  have hl : L.Nonempty := image_nonempty.mpr h
  have he := min'_mem L hl
  obtain ⟨Y,hy,hey⟩ := mem_image.mp he
  unfold chooseOutput
  dsimp only
  rw [dif_pos hl,← hey]
  simpa using hy

def anchorOutput (Y : Finset ℤ) : Finset ℤ :=
  if h : Y.Nonempty then Y.image fun x => -(Y.min' h)+x else ∅

def solveLine (S : Finset ℤ) (T : ℤ → ℕ) : Finset ℤ :=
  anchorOutput (chooseOutput (fromTable true S T))

theorem line_recovers : Encoding.Recovers promise solveLine := by
  intro X hx _
  let D := fromTable true (supp X) (C X)
  obtain ⟨sound,hc,_⟩ := fromTable_16B true X hx (C X) (fun _ _ => rfl)
  obtain ⟨Z,⟨hz,_⟩,_⟩ := hc X rfl
  have hd : D.Nonempty := ⟨Z,hz⟩
  have he : C X = C (chooseOutput D) := sound _ (chooseOutput_mem D hd)
  have hy : (chooseOutput D).Nonempty := card_pos.mp ((same_size he) ▸ card_pos.mpr hx)
  change 0 ∈ anchorOutput (chooseOutput D) ∧ C X = C (anchorOutput (chooseOutput D))
  rw [anchorOutput,dif_pos hy]
  exact ⟨mem_image.mpr ⟨_,min'_mem _ hy,neg_add_cancel _⟩,he.trans (C_shift _ _).symm⟩

def solveGrid (d : ℕ) := Encoding.transfer (fun S : Finset (Fin d → ℤ) =>
    Encoding.code (Encoding.radius S)) solveLine

theorem grid_recovers {d : ℕ} (hd : 0 < d) (X : Finset (Fin d → ℤ)) (hx : X.Nonempty)
    (hm : (M X:ℝ) ≤ (X.card:ℝ)^(5/2:ℝ)*max (1/256:ℝ) (1/10000*√(Real.log X.card))) :
    let Y := solveGrid d (supp X) (C X)
    0 ∈ Y ∧ C X = C Y ∧ Congruent X Y := by
  obtain ⟨h0,hc⟩ := Encoding.to_lattice d promise solveLine line_recovers X hx hm
  exact ⟨h0,hc,lattice_unique hd X _ hc hm⟩

theorem line_work : ∃ P : Polynomial ℕ, ∀ X : Finset ℤ, X.Nonempty →
    promise X.card (E X) (M X) →
    totalWork true (supp X) (C X) ≤ P.eval (supp X).card := by
  obtain ⟨P,hP⟩ := polynomial_all_sizes (G := ℤ) 1 (by norm_num)
  exact ⟨P,fun X hx hp => (hP X hx (promise_scale (card_pos.mpr hx) hp) true (C X)
    (fun _ _ => rfl)).2.2⟩

end PhaseRecovery.Lattice
#print axioms PhaseRecovery.Lattice.grid_recovers
#print axioms PhaseRecovery.Lattice.line_work
