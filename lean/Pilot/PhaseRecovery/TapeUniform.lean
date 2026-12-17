import Pilot.PhaseRecovery.TapeMixed

open Filter Finset Real
namespace PhaseRecovery.Tape
open LinearPool Uniform

theorem uniform_logarithmic (a : ℝ) (_ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (X : Finset G), X.card = n →
      (M X:ℝ) ≤ a*(n:ℝ)^(5/2:ℝ)*√(log n) →
      (freeBudget X:ℝ) ≤ 201600*(max 1 a)^2*log n := by
  let c := (1000 * max 1 a)^14
  have hc : 0 < c := by unfold c; positivity
  have hlim := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 7 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 3,hlim.eventually (gt_mem_nhds (one_div_pos.mpr hc)),
    hlog.eventually (eventually_ge_atTop 1)] with n hn ht hl G _ _ X hx hm
  subst n
  have hn0 : (0:ℝ) < X.card := by exact_mod_cast (show 0 < X.card by omega)
  apply logarithmic X _ (le_max_left _ _) hn hl
  · simp only [Function.comp_apply,one_mul,add_zero] at ht
    have h := (div_lt_div_iff₀ hn0 hc).mp ht
    unfold c at h
    linarith only [h]
  · exact hm.trans (by gcongr; exact le_max_right _ _)

theorem uniform_large (a : ℝ) (ha : 0 < a) :
    ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (X : Finset G), X.card = n →
      (M X:ℝ) ≤ a*(n:ℝ)^(5/2:ℝ)*√(log n) → 2^freeBudget X ≤ n^d := by
  obtain ⟨d,hd⟩ := exists_nat_gt (201600 * (max 1 a)^2 * log 2)
  refine ⟨d,?_⟩
  filter_upwards [uniform_logarithmic a ha,eventually_ge_atTop 2] with n h hn G _ _ X hx hm
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h0 : (0:ℝ) < n := by linarith
  have hlog : log ((2:ℝ)^freeBudget X) ≤ log ((n:ℝ)^d) := by
    rw [log_pow,log_pow]
    calc
      _ ≤ 201600 * (max 1 a)^2 * log n * log 2 :=
        mul_le_mul_of_nonneg_right (h G X hx hm) (log_nonneg (by norm_num))
      _ = 201600 * (max 1 a)^2 * log 2 * log n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hd.le (log_nonneg h1)
  have hh := (log_le_log_iff (by positivity : (0:ℝ) < 2^freeBudget X) (by positivity : (0:ℝ) < (n:ℝ)^d)).mp hlog
  exact_mod_cast hh

theorem uniform_choices (a : ℝ) (ha : 0 < a) :
    ∃ d : ℕ, ∀ (G : Type) [AddCommGroup G] [LinearOrder G] (X : Finset G), X.Nonempty →
      (M X:ℝ) ≤ a*(X.card:ℝ)^(5/2:ℝ)*√(log X.card) →
        2^freeBudget X ≤ (supp X).card^d := by
  obtain ⟨d,hd⟩ := uniform_large a ha
  obtain ⟨N,hN⟩ := eventually_atTop.1 hd
  refine ⟨max d (smallCap N),?_⟩
  intro G _ _ X hx hm
  have hn := input_count X
  have hpos := (card_pos.mpr hx).trans_le hn
  by_cases h : N ≤ X.card
  · exact (hN X.card h G X rfl hm).trans ((Nat.pow_le_pow_left hn d).trans
      (Nat.pow_le_pow_right hpos (le_max_left _ _)))
  by_cases hs : 2 ≤ (supp X).card
  · exact (Nat.pow_le_pow_left hs _).trans (Nat.pow_le_pow_right hpos
      ((small_budget X hx N (by omega)).trans (le_max_right _ _)))
  have hc : X.card = 1 := by have := card_pos.mpr hx; omega
  have hz : poolSlack X = 0 := by simp [poolSlack,hc]
  have hb : freeBudget X = 0 := by simp [freeBudget,hz,hc,budget,cap]
  rw [hb,pow_zero,show (supp X).card = 1 by omega,one_pow]

theorem uniform_work (a : ℝ) (ha : 0 < a) :
    ∃ P : Polynomial ℕ, ∀ (G : Type) [AddCommGroup G] [LinearOrder G] (X : Finset G), X.Nonempty →
      (M X:ℝ) ≤ a*(X.card:ℝ)^(5/2:ℝ)*√(log X.card) → ∀ flag records,
      (∀ i ∈ supp X, records i = C X i) →
      let D := fromTable flag (supp X) records
      (∀ Z ∈ D, C X = C Z) ∧ (∀ Z : Finset G, C X = C Z → ∃! Y, Y ∈ D ∧ related flag Z Y) ∧
      totalWork flag (supp X) records ≤ P.eval (supp X).card := by
  obtain ⟨d,hd⟩ := uniform_choices a ha
  refine ⟨workPolynomial d,?_⟩
  intro G _ _ X hx hm flag records hr
  obtain ⟨hs,hc,_⟩ := fromTable_16B flag X hx records hr
  refine ⟨hs,hc,?_⟩
  rw [eval_workPolynomial]
  exact (work_le flag X hx records hr).trans (totalCap_mono _ (hd G X hx hm))

theorem uniform_16B (a : ℝ) (ha : 0 < a) :
    ∃ P : Polynomial ℕ, ∀ (qs : List ℕ) (X : Finset (Space qs)), X.Nonempty →
      (M X:ℝ) ≤ a*(X.card:ℝ)^(5/2:ℝ)*√(Real.log X.card) → ∀ flag (s : Stream),
      (∃ xs : List Stream, xs.Perm (records (coordKey qs) (supp X) (C X)) ∧ xs.flatten = s) →
      let r := coordSolutions qs flag s
      (∀ Z ∈ r.1, C X = C Z) ∧
      (∀ Z : Finset (Space qs), C X = C Z → ∃! Y, Y ∈ r.1 ∧ related flag Z Y) ∧
        r.2 ≤ P.eval s.length := by
  obtain ⟨P,hP⟩ := uniform_work a ha
  refine ⟨2*Polynomial.X + (5*Polynomial.X^2 + 2*Polynomial.X + P),?_⟩
  rintro qs X hx ht flag _ ⟨xs,hp,rfl⟩
  letI : Inhabited (Space qs) := ⟨0⟩
  obtain ⟨hs,hc,hw⟩ := hP (Space qs) X hx ht flag (C X) (fun _ _ => rfl)
  obtain ⟨hk,he,hb⟩ := prepare_spec (coord_read qs) (coord_meter qs) X xs hp
  have hl : (supp X).card ≤ xs.flatten.length :=
    (key_count (coord_read qs) (supp X) (C X)).trans_eq hp.flatten.length_eq.symm
  dsimp only [coordSolutions,allFromBits]
  rw [splitRows_exact (coord_meter qs) _ _ xs hp]
  dsimp only [enumerateM]
  rw [hk,he]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_ofNat]
  exact ⟨hs,hc,Nat.add_le_add_left (Nat.add_le_add hb (hw.trans (Encoding.nat_eval_mono P hl))) _⟩

end PhaseRecovery.Tape
#print axioms PhaseRecovery.Tape.uniform_choices
#print axioms PhaseRecovery.Tape.uniform_work
#print axioms PhaseRecovery.Tape.uniform_16B
