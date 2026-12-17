import Pilot.PhaseRecovery.ModSupport

open Finset
noncomputable section
namespace PhaseRecovery.Laurent

def hits (X Z J : Finset ℤ) (i : ℤ) := J.biUnion fun j => X.filter fun x => x+(i-j) ∈ Z

theorem mem_hits (X Z J : Finset ℤ) (i x : ℤ) :
    x ∈ hits X Z J i ↔ x ∈ X ∧ ∃ j ∈ J, x+(i-j) ∈ Z := by
  simp only [hits,mem_biUnion,mem_filter]; grind

theorem hits_split (X Z Y J : Finset ℤ) (i : ℤ) :
    hits X Z J i ⊆ hits X Y J i ∪ hits X (Z \ Y) J i := by
  intro x hx
  obtain ⟨hx,j,hj,hz⟩ := (mem_hits _ _ _ _ _).mp hx
  rw [mem_union,mem_hits,mem_hits]
  by_cases h : x+(i-j) ∈ Y
  · exact Or.inl ⟨hx,j,hj,h⟩
  · exact Or.inr ⟨hx,j,hj,mem_sdiff.mpr ⟨hz,h⟩⟩

theorem hits_cost (X Z J : Finset ℤ) (i : ℤ) : (hits X Z J i).card ≤ J.card*Z.card := by
  refine card_biUnion_le.trans ?_
  rw [← sum_const_nat (s := J) (m := Z.card) (f := fun _ => Z.card) (fun _ _ => rfl)]
  refine sum_le_sum fun j _ => ?_
  exact card_le_card_of_injOn (fun x => x+(i-j)) (fun _ hx => (mem_filter.mp hx).2)
    (fun _ _ _ _ he => add_right_cancel he)

theorem hits_estimate (X Z J : Finset ℤ) (i : ℤ) (d k : ℕ) (hk : J.card ≤ k)
    (he : (∑ j ∈ J, ((X.filter fun x => x+(i-j) ∈ Z).card - d)^2) ≤ E X) :
    ((hits X Z J i).card:ℝ) ≤ d*(k:ℝ)+Real.sqrt (k*(E X:ℝ)) := by
  let f (j : ℤ) := (X.filter fun x => x+(i-j) ∈ Z).card
  have h : (hits X Z J i).card ≤ d*k + ∑ j ∈ J, (f j-d) := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ j ∈ J, (d+(f j-d)) := sum_le_sum fun j _ => by change f j ≤ _; omega
      _ ≤ _ := by rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,mul_comm J.card]; gcongr
  have hs := sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℕ)) (fun j => f j - d)
  simp only [one_mul,one_pow,← card_eq_sum_ones] at hs
  have ht := hs.trans (Nat.mul_le_mul hk he)
  refine (show ((hits X Z J i).card:ℝ) ≤ d*(k:ℝ)+↑(∑ j ∈ J, (f j-d)) by exact_mod_cast h).trans ?_
  apply add_le_add le_rfl
  exact Real.le_sqrt_of_sq_le (by exact_mod_cast ht)

theorem hits_diff (X J : Finset ℤ) (i : ℤ) (k : ℕ) (hk : J.card ≤ k) :
    ((hits X X (J.erase i) i).card:ℝ) ≤ (k:ℝ)+Real.sqrt (k*(E X:ℝ)) := by
  have h := Distance.diff_excess_sq X (J.erase i) i (by simp)
  have hn (j : ℤ) : C X (j-i) = C X (i-j) := by
    unfold C
    refine card_bij' (fun x _ => x+(j-i)) (fun y _ => y+(i-j)) ?_ ?_ ?_ ?_
    · intro x hx; exact mem_filter.mpr ⟨(mem_filter.mp hx).2,by rw [show x+(j-i)+(i-j)=x by ring]; exact (mem_filter.mp hx).1⟩
    · intro y hy; exact mem_filter.mpr ⟨(mem_filter.mp hy).2,by rw [show y+(i-j)+(j-i)=y by ring]; exact (mem_filter.mp hy).1⟩
    · intro x _; ring
    · intro y _; ring
  have h1 : (∑ j ∈ J.erase i, (C X (i-j)-1)^2) ≤ E X := by
    refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) h
    rw [hn j]
  simpa only [Nat.cast_one,one_mul] using hits_estimate X X (J.erase i) i 1 k (card_erase_le.trans hk) h1

theorem hits_sum (X J : Finset ℤ) (i : ℤ) (k : ℕ) (hk : J.card ≤ k) :
    ((hits X (X.image (fun x => -x)) J i).card:ℝ) ≤ 2*(k:ℝ)+Real.sqrt (k*(E X:ℝ)) := by
  have h := Distance.sum_excess_sq X J (-i)
  have he (j : ℤ) : sumStarts X (-i+j) = X.filter (fun x => x+(i-j) ∈ X.image (fun x => -x)) := by
    ext x
    simp only [sumStarts,mem_filter,mem_image]
    refine and_congr_right fun _ => ⟨fun hx => ⟨_,hx,by ring⟩,?_⟩
    rintro ⟨y,hy,hxy⟩; rw [show -i+j-x=y by omega]; exact hy
  simp_rw [he] at h
  simpa only [Nat.cast_ofNat] using hits_estimate X _ J i 2 k hk h

theorem common_cover {p : ℤ} (hp : Prime p) (X Z : Finset ℤ) (A B : Poly)
    (h : A*binary X = B*binary Z) (ha : (keys p A).Nonempty) (hne : X ≠ Z) :
    ∃ i, X ∩ Z ⊆ hits X X ((keys p A).erase i) i ∪ hits X Z ((keys p B).erase i) i := by
  obtain ⟨i,hi⟩ := different_at hp X Z A B h ha hne
  refine ⟨i,?_⟩
  intro x hx
  obtain ⟨hx,hz⟩ := mem_inter.mp hx
  rw [mem_union,mem_hits,mem_hits]
  by_contra! hn
  have hl := isolate p X A x i (fun he => hn.1 hx (by exact he.choose) he.choose_spec.1 he.choose_spec.2)
  have hr := isolate p Z B x i (fun he => hn.2 hx (by exact he.choose) he.choose_spec.1 he.choose_spec.2)
  rw [h,binary_apply,if_pos hx,mul_one] at hl
  rw [binary_apply,if_pos hz,mul_one] at hr
  apply hi
  convert dvd_sub hr hl using 1 <;> ring

theorem reverse_cover (p : ℤ) (X Z : Finset ℤ) (A B : Poly)
    (h : A*binary X = B*binary Z) (ha : (keys p A).Nonempty) :
    ∃ i, X ⊆ hits X X ((keys p A).erase i) i ∪ hits X Z (keys p B) i := by
  obtain ⟨i,hi⟩ := ha
  refine ⟨i,?_⟩
  intro x hx
  rw [mem_union,mem_hits,mem_hits]
  by_contra! hn
  have hl := isolate p X A x i (fun he => hn.1 hx he.choose he.choose_spec.1 he.choose_spec.2)
  have hr : p ∣ (B*binary Z) (x+i) := by
    rw [conv]
    apply Finset.dvd_sum
    intro j _
    by_cases hd : p ∣ B j
    · exact dvd_mul_of_dvd_left hd _
    rw [binary_apply,add_sub_assoc,if_neg (hn.2 hx j ((keys_mem _ _ _).mpr hd)),mul_zero]
    exact dvd_zero _
  rw [h,binary_apply,if_pos hx,mul_one] at hl
  exact (keys_mem _ _ _).mp hi (by convert dvd_sub hr hl using 1; ring)

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.common_cover
#print axioms PhaseRecovery.Laurent.reverse_cover
