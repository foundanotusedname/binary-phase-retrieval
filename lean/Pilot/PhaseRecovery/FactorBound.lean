import Pilot.PhaseRecovery.FactorCover

open Finset
noncomputable section
namespace PhaseRecovery.Laurent

def factorBound (X : Finset ℤ) (t k : ℕ) : Prop :=
  (X.card:ℝ) - t ≤ (3+(t:ℝ))*k + 2*Real.sqrt ((k:ℝ)*E X)

theorem cost_combine (X Z Y J L : Finset ℤ) (i k : ℤ) (t r : ℕ)
    (hj : J.card ≤ r) (hl : L.card ≤ r) (ht : (Z \ Y).card ≤ t)
    (hc : X.card ≤ t + (hits X X (J.erase i) i ∪ hits X Z L k).card)
    (hy : ((hits X Y L k).card:ℝ) ≤ 2*(r:ℝ)+Real.sqrt ((r:ℝ)*E X)) : factorBound X t r := by
  have he := (card_le_card (hits_split X Z Y L k)).trans (card_union_le _ _)
  have hh := (hits_cost X (Z \ Y) L k).trans (Nat.mul_le_mul hl ht)
  have hn : X.card ≤ t + (hits X X (J.erase i) i).card + (hits X Y L k).card + r*t := by
    have hu := card_union_le (hits X X (J.erase i) i) (hits X Z L k)
    omega
  have hn' := (Nat.cast_le (α := ℝ)).mpr hn
  push_cast at hn'
  unfold factorBound
  linarith only [hn',hy,hits_diff X J i r hj]

theorem factor_common {p : ℤ} (hp : Prime p) (X Z : Finset ℤ) (A B : Poly) (k : ℕ)
    (h : A*binary X = B*binary Z) (ha : (keys p A).card = k) (hb : (keys p B).card = k)
    (hk : 0 < k) (hne : X ≠ Z) (hs : X.card = Z.card) : factorBound X (X \ Z).card k := by
  obtain ⟨i,hi⟩ := common_cover hp X Z A B h (card_pos.mp (ha.symm ▸ hk)) hne
  have hj : ((keys p B).erase i).card ≤ k := card_erase_le.trans hb.le
  refine cost_combine X Z X (keys p A) ((keys p B).erase i) i i _ k ha.le hj ?_ ?_ ?_
  · exact (card_sdiff_comm hs.symm).le
  · have he := card_sdiff_add_card_inter X Z
    exact he.ge.trans (Nat.add_le_add_left (card_le_card hi) _)
  · have h' := hits_diff X (keys p B) i k hb.le
    linarith only [h',Nat.cast_nonneg (α := ℝ) k]

theorem factor_reverse {p : ℤ} (X Z : Finset ℤ) (A B : Poly) (k : ℕ)
    (h : A*binary X = B*binary (Z.image (fun x => -x))) (ha : (keys p A).card = k)
    (hb : (keys p B).card = k) (hk : 0 < k) (hs : X.card = Z.card) : factorBound X (X \ Z).card k := by
  obtain ⟨i,hi⟩ := reverse_cover p X _ A B h (card_pos.mp (ha.symm ▸ hk))
  refine cost_combine X _ (X.image (fun x => -x)) (keys p A) (keys p B) i i _ k ha.le hb.le ?_
    ((card_le_card hi).trans (Nat.le_add_left _ _)) (hits_sum X _ _ _ hb.le)
  have he : Z.image (fun x => -x) \ X.image (fun x => -x) ⊆ (Z \ X).image (fun x => -x) := by
    intro j hj
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,fun hx' => hn (mem_image_of_mem _ hx')⟩,rfl⟩
  exact (card_le_card he).trans (card_image_le.trans (card_sdiff_comm hs.symm).le)

theorem factor_align {p : ℤ} (hp : Prime p) (X Y Z : Finset ℤ) (A B : Poly) (k : ℕ)
    (h : A*binary X = B*binary Y) (ha : (keys p A).card = k) (hb : (keys p B).card = k)
    (hk : 0 < k) (hne : X ≠ Z) (hs : X.card = Z.card) (hz : Rep Y Z) :
    factorBound X (X \ Z).card k := by
  have hw (w : ℤ) : (mono w 1*A)*binary X = B*binary (Y.image (fun x => w+x)) := by
    rw [mul_assoc,h,shift_binary]; ring
  obtain ⟨w,hw'|hw'⟩ := hz
  · exact factor_common hp X Z (mono w 1*A) B k (by rw [hw']; exact hw w) ((shift_count _ _ _).trans ha) hb hk hne hs
  · have he : Z.image (fun x => -x) = Y.image (fun x => -w+x) := by
      rw [hw',image_image]; congr 1; funext x; rw [Function.comp_apply]; ring
    exact factor_reverse (p := p) X Z (mono (-w) 1*A) B k (by rw [he]; exact hw (-w))
      ((shift_count _ _ _).trans ha) hb hk hs

theorem rep_neg (Y Z : Finset ℤ) (hz : Rep Y Z) : Rep (Y.image (fun x => -x)) Z := by
  obtain ⟨w,hw|hw⟩ := hz
  · refine ⟨w,Or.inr ?_⟩
    rw [hw,image_image]; simp [Function.comp_def]
  · refine ⟨w,Or.inl ?_⟩
    rw [hw,image_image]; simp [Function.comp_def,sub_eq_add_neg]

theorem factor_table (X Y : Finset ℤ) (P Q : Poly) (hx : binary X = P*Q)
    (hy : binary Y = rev P*Q) : C X = C Y := by
  funext i
  have h : binary X*rev (binary X) = binary Y*rev (binary Y) := by
    rw [hx,hy,rev_mul,rev_mul,rev_rev]; ring
  have he := congrArg (fun R : Poly => R (0-i)) h
  dsimp only at he
  rw [auto_binary,auto_binary] at he
  exact_mod_cast he

theorem factor_data {p : ℤ} (hp : Prime p) (X Y Z : Finset ℤ) (P Q : Poly)
    (hx : binary X = P*Q) (hy : binary Y = rev P*Q) (hne : ¬Congruent X Y) (hz : Rep Y Z) :
    X ≠ Z ∧ X.card = Z.card ∧ (keys p P).Nonempty ∧ (keys p Q).Nonempty := by
  have hn : X ≠ Z := by rintro rfl; exact hne hz
  have hs := same_size ((factor_table X Y P Q hx hy).trans (rep_C hz).symm)
  have hX : 0 < X.card := by
    by_contra! h
    exact hn ((card_eq_zero.mp (Nat.eq_zero_of_le_zero h)).trans
      (card_eq_zero.mp (Nat.eq_zero_of_le_zero (hs ▸ h))).symm)
  have hm := mark_mass_mul p P Q
  rw [← hx,binary_mass X p hp.not_dvd_one,mark_eq,mark_eq] at hm
  have hpos : 0 < (keys p P).card * (keys p Q).card := by
    exact lt_of_lt_of_le hX (by exact_mod_cast hm)
  exact ⟨hn,hs,card_pos.mp (Nat.pos_of_mul_pos_right hpos),card_pos.mp (Nat.pos_of_mul_pos_left hpos)⟩

theorem factor_both {p : ℤ} (hp : Prime p) (X Y Z : Finset ℤ) (P Q : Poly)
    (hx : binary X = P*Q) (hy : binary Y = rev P*Q) (hne : ¬Congruent X Y) (hz : Rep Y Z)
    (D F : Poly) (hd : (keys p D).Nonempty) (hf : (keys p F).Nonempty)
    (hcD : (keys p (D*P)).card = (keys p (rev D*P)).card)
    (hcF : (keys p (F*Q)).card = (keys p (rev F*Q)).card) :
    factorBound X (X \ Z).card (min (keys p (D*rev P)).card (keys p (F*rev Q)).card) := by
  obtain ⟨hn,hs,hp',hq'⟩ := factor_data hp X Y Z P Q hx hy hne hz
  rcases le_total (keys p (D*rev P)).card (keys p (F*rev Q)).card with h|h
  · rw [min_eq_left h]
    have he : (D*rev P)*binary X = (D*P)*binary Y := by rw [hx,hy]; ring
    have h0 : (keys p (rev P)).Nonempty := card_pos.mp (by rw [rev_count]; exact card_pos.mpr hp')
    have h1 : (keys p (D*P)).card = (keys p (D*rev P)).card := by
      rw [← rev_count p (D*rev P),rev_mul,rev_rev]
      exact hcD
    exact factor_align hp X Y Z _ _ _ he rfl h1 (card_pos.mpr (survives_mul hp _ _ hd h0)) hn hs hz
  · rw [min_eq_right h]
    have he : (F*rev Q)*binary X = (F*Q)*binary (Y.image (fun x => -x)) := by
      rw [neg_binary,hx,hy,rev_mul,rev_rev]; ring
    have h0 : (keys p (rev Q)).Nonempty := card_pos.mp (by rw [rev_count]; exact card_pos.mpr hq')
    have h1 : (keys p (F*Q)).card = (keys p (F*rev Q)).card := by
      rw [← rev_count p (F*rev Q),rev_mul,rev_rev]
      exact hcF
    exact factor_align hp X _ Z _ _ _ he rfl h1 (card_pos.mpr (survives_mul hp _ _ hf h0)) hn hs (rep_neg _ _ hz)

theorem theorem_B2 {p : ℤ} (hp : Prime p) (X Y Z : Finset ℤ) (P Q : Poly)
    (hx : binary X = P*Q) (hy : binary Y = rev P*Q) (hne : ¬Congruent X Y) (hz : Rep Y Z) :
    factorBound X (X \ Z).card (min (keys p P).card (keys p Q).card) ∧
    ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → factorBound X (X \ Z).card
      (min (keys p (diff a * P)).card (keys p (diff b * Q)).card) := by
  have h1 : (keys p 1).Nonempty := by
    exact ⟨0,(keys_mem _ _ _).mpr (by change ¬ p ∣ mono 0 1 0; simpa [mono_apply] using hp.not_dvd_one)⟩
  constructor
  · have h := factor_both hp X Y Z P Q hx hy hne hz 1 1 h1 h1
      (by rw [rev_one]) (by rw [rev_one])
    simpa only [one_mul,rev_count] using h
  intro a b ha hb
  have h := factor_both hp X Y Z P Q hx hy hne hz (diff (-a)) (diff (-b))
    (survives_diff hp _ (neg_ne_zero.mpr ha)) (survives_diff hp _ (neg_ne_zero.mpr hb))
    (by rw [rev_diff,neg_neg,diff_count]) (by rw [rev_diff,neg_neg,diff_count])
  rw [← rev_count p (diff (-a)*rev P),← rev_count p (diff (-b)*rev Q),rev_mul,rev_mul,
    rev_diff,rev_diff,neg_neg,neg_neg,rev_rev,rev_rev] at h
  exact h


theorem theorem_B2_min {p : ℤ} (hp : Prime p) (X Y : Finset ℤ) (P Q : Poly)
    (hx : binary X = P*Q) (hy : binary Y = rev P*Q) (hne : ¬Congruent X Y) :
    ∃ Z, Rep Y Z ∧ (∀ W, Rep Y W → (X \ Z).card ≤ (X \ W).card) ∧
      factorBound X (X \ Z).card (min (keys p P).card (keys p Q).card) ∧
      ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → factorBound X (X \ Z).card
        (min (keys p (diff a * P)).card (keys p (diff b * Q)).card) := by
  obtain ⟨Z,hz,hm⟩ := minimum_rep X Y
  exact ⟨Z,hz,hm,theorem_B2 hp X Y Z P Q hx hy hne hz⟩

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.theorem_B2

#print axioms PhaseRecovery.Laurent.theorem_B2_min
