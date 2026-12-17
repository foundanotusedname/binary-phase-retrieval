import Pilot.PhaseRecovery.Dissociated
import Pilot.PhaseRecovery.LogRank

open Real Filter Asymptotics
noncomputable section
namespace PhaseRecovery.Box
open Coherence Clip

theorem small_alignment (X Y : Finset ℤ) (hc : C X = C Y)
    (hmin : ∀ A, Rep Y A → (X \ Y).card ≤ (X \ A).card)
    (hn : 1024 ≤ X.card) (hm : 10000*M X ≤ X.card^3) :
    32*(X.card + 2*X.card*(X \ Y).card + E X) ≤ X.card^2 := by
  have hn0 : (1024:ℝ) ≤ X.card := by exact_mod_cast hn
  have he : (X.card:ℝ)*E X ≤ M X := by exact_mod_cast nE_le_M X
  have hm0 : 10000*(M X:ℝ) ≤ (X.card:ℝ)^3 := by exact_mod_cast hm
  have ha := alignment_two X Y hc _ hmin
  rw [← M_congr hc] at ha
  have hh := (Nat.cast_le (α := ℝ)).mpr ha
  push_cast [Nat.cast_sub (show 1 ≤ X.card by omega),Nat.cast_sub (show 2 ≤ X.card by omega)] at hh
  have hal : (X.card:ℝ)^2 * (2*((X \ Y).card:ℝ)) ≤ 16*M X :=
    Lattice.align_real (by linarith) (by positivity) (by positivity) (by positivity) he hm0 (by linarith only [hh])
  have hn2 := mul_le_mul_of_nonneg_right hn0 (sq_nonneg (X.card:ℝ))
  have ht : 32*((X.card:ℝ)+2*X.card*(X \ Y).card+E X) ≤ (X.card:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<X.card by linarith)
    linarith only [hn2,hm0,he,hal,Nat.cast_nonneg (α := ℝ) (M X)]
  exact_mod_cast ht

variable {α : Type*} {l : Filter α}

theorem eventual_conditions (X Y : α → Finset ℤ) (hc : ∀ i, C (X i) = C (Y i))
    (hmin : ∀ i A, Rep (Y i) A → (X i \ Y i).card ≤ (X i \ A).card)
    (hn : Tendsto (fun i => (X i).card) l atTop)
    (hm : (fun i => (M (X i):ℝ)) =o[l] (fun i => ((X i).card:ℝ)^3)) :
    ∀ᶠ i in l, 1024 ≤ (X i).card ∧ M (X i) ≤ (X i).card^3 ∧
      32*((X i).card+2*(X i).card*(X i \ Y i).card+E (X i)) ≤ (X i).card^2 := by
  filter_upwards [hn.eventually (eventually_ge_atTop 1024),hm.bound (by norm_num : (0:ℝ)<1/10000)] with i hi hi'
  have ha : 10000*M (X i) ≤ (X i).card^3 := by
    have hp : (M (X i):ℝ) ≤ 1/10000*((X i).card:ℝ)^3 := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (M (X i))),abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) (X i).card) 3)] using hi'
    have hq : 10000*(M (X i):ℝ) ≤ ((X i).card:ℝ)^3 := by linarith only [hp]
    exact_mod_cast hq
  exact ⟨hi,by omega,small_alignment _ _ (hc i) (hmin i) hi ha⟩

theorem eventual_dimension (X Y : α → Finset ℤ) (hc : ∀ i, C (X i) = C (Y i))
    (hmin : ∀ i A, Rep (Y i) A → (X i \ Y i).card ≤ (X i \ A).card)
    (hn : Tendsto (fun i => (X i).card) l atTop)
    (hm : (fun i => (M (X i):ℝ)) =o[l] (fun i => ((X i).card:ℝ)^3))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ i in l, ∀ w₀ ∈ W (X i) (Y i), ∀ D : Finset ℤ,
      MaximalIn D ((W (X i) (Y i)).image (fun w => w-w₀)) →
      (3-δ)*log (X i).card / log (log (X i).card) ≤ D.card := by
  have hn' : Tendsto (fun i => ((X i).card:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hll := tendsto_log_atTop.comp (tendsto_log_atTop.comp hn')
  filter_upwards [eventual_conditions X Y hc hmin hn hm,hll.eventually (eventually_gt_atTop (3*loss/δ))] with i hi ht
  intro w₀ hw D hd
  have hx := Finset.card_pos.mp (show 0 < (X i).card from lt_of_lt_of_le (by norm_num) hi.1)
  exact rank_epsilon (le_trans (by norm_num) hi.1) (rank_pos (hc i) hw hd)
    (B8_dimension _ _ (hc i) hx w₀ hw hi.2.1 hi.2.2 D hd) hδ ht

theorem eventual_B8 (X Y : α → Finset ℤ) (hc : ∀ i, C (X i) = C (Y i))
    (hne : ∀ i, ¬ Congruent (X i) (Y i))
    (hmin : ∀ i A, Rep (Y i) A → (X i \ Y i).card ≤ (X i \ A).card)
    (hn : Tendsto (fun i => (X i).card) l atTop)
    (hm : (fun i => (M (X i):ℝ)) =o[l] (fun i => ((X i).card:ℝ)^3)) :
    ∀ᶠ i in l, (∀ w₀ ∈ W (X i) (Y i),
      (∀ h ∈ bohr (W (X i) (Y i)) w₀, ((X i).card:ℝ)^2/2 ≤ ‖chars (X i) h‖^2) ∧
      MeasureTheory.volume.real (bohr (W (X i) (Y i)) w₀) ≤ 56 / ((X i).card:ℝ)^3) ∧
      ∀ (r : ℕ) (b : ℤ) (a : Fin r → ℤ) (L : Fin r → ℕ), 0 < r → (∀ j, 0 < L j) →
        Covers (W (X i) (Y i)) b a L →
        ((X i).card:ℝ)^3 / (56 * (1+(r:ℝ)/(1/262144))^r) ≤ ∏ j, (L j:ℝ) := by
  filter_upwards [eventual_conditions X Y hc hmin hn hm] with i hi
  have hx := Finset.card_pos.mp (show 0 < (X i).card from lt_of_lt_of_le (by norm_num) hi.1)
  have hw : (W (X i) (Y i)).Nonempty := by
    have hsub : ¬ X i ⊆ Y i := by
      intro h
      have heq := Finset.eq_of_subset_of_card_le h (same_size (hc i)).ge
      exact hne i ⟨0,Or.inl (by simpa using heq)⟩
    obtain ⟨w,hw⟩ := Finset.sdiff_nonempty.mpr hsub
    exact ⟨w,Finset.mem_union_left _ hw⟩
  exact ⟨fun w₀ hw₀ => ⟨fun h hb => B8_point _ _ (hc i) hx w₀ hw₀ hi.2.1 hi.2.2 h hb,
    B8_volume _ _ (hc i) hx w₀ hw₀ hi.2.1 hi.2.2⟩,
    fun _ b a L hr hl hb => B8_box _ _ (hc i) hx hw hi.2.1 hi.2.2 b a L hr hl hb⟩

end PhaseRecovery.Box
#print axioms PhaseRecovery.Box.eventual_dimension
#print axioms PhaseRecovery.Box.eventual_B8
