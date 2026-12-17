import Pilot.PhaseRecovery.Skew

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace PhaseRecovery.Coherence
open Torus Clip Orbit

def key (p : ℤ × ℤ) := p.2 - p.1

def amp (h : T) (p : ℤ × ℤ) := fourier p.2 h - conj (fourier p.1 h)

def keys (X Y : Finset ℤ) := (X ×ˢ Y).image key

def fiber (X Y : Finset ℤ) (d : ℤ) := (X ×ˢ Y).filter (fun p => key p = d)

def coeffXY (X Y : Finset ℤ) (h : T) (d : ℤ) : ℂ := ∑ p ∈ fiber X Y d, amp h p

theorem skew_sum (X Y : Finset ℤ) (h t : T) :
    skew X Y h t = ∑ p ∈ X ×ˢ Y, amp h p * fourier (key p) t := by
  rw [skew,chars,chars,chars,chars,map_sum,map_sum,mul_sum,mul_sum,← sum_sub_distrib,sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  simp only [amp,key,char_add,sub_eq_add_neg,fourier_add,fourier_neg,map_mul]
  ring

theorem skew_poly (X Y : Finset ℤ) (h : T) : skew X Y h = poly (keys X Y) (coeffXY X Y h) := by
  have hm : ∀ p ∈ X ×ˢ Y, key p ∈ keys X Y := fun p hp => mem_image_of_mem _ hp
  funext t
  rw [skew_sum,← sum_fiberwise_of_maps_to hm,poly]
  refine sum_congr rfl fun d _ => ?_
  rw [coeffXY,fiber,sum_mul]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

theorem amp_sq (h : T) (p : ℤ × ℤ) :
    ‖amp h p‖^2 = 2-2*(fourier p.2 h * fourier p.1 h).re := by
  rw [amp,← Complex.normSq_eq_norm_sq,Complex.normSq_sub,starRingEnd_self_apply,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,Complex.norm_conj,char_norm,char_norm]
  ring

theorem amp_energy (X Y : Finset ℤ) (h : T) :
    (∑ p ∈ X ×ˢ Y, ‖amp h p‖^2) = 2*(X.card:ℝ)*Y.card - 2*(chars Y h * chars X h).re := by
  have he : chars Y h * chars X h = ∑ p ∈ X ×ˢ Y, fourier p.2 h * fourier p.1 h := by
    rw [chars,chars,mul_sum,sum_product]
    exact sum_congr rfl fun x _ => sum_mul _ _ _
  simp only [amp_sq,he,Complex.re_sum,sum_sub_distrib,← mul_sum,sum_const,card_product,nsmul_eq_mul,Nat.cast_mul]
  ring

theorem amp_le (h : T) (p : ℤ × ℤ) : ‖amp h p‖^2 ≤ 4 := by
  have hh := norm_sub_le (fourier p.2 h) (conj (fourier p.1 h))
  rw [Complex.norm_conj,char_norm,char_norm] at hh
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (by norm_num)

theorem fiber_loss (X Y : Finset ℤ) (h : T) (d : ℤ) :
    (∑ p ∈ fiber X Y d, ‖amp h p‖^2) ≤ ‖coeffXY X Y h d‖^2 +
      ∑ p ∈ fiber X Y d, if 1 < mixed X Y (key p) then (4:ℝ) else 0 := by
  have hc : (fiber X Y d).card = mixed X Y d := mixed_edges X Y d
  by_cases hn : 1 < (fiber X Y d).card
  · refine le_add_of_nonneg_of_le (sq_nonneg _) (sum_le_sum fun p hp => ?_)
    rw [(mem_filter.mp hp).2,if_pos (hc ▸ hn)]
    exact amp_le h p
  · apply le_add_of_le_of_nonneg _ (sum_nonneg fun p _ => by split <;> norm_num)
    unfold coeffXY
    have he : (fiber X Y d).card = 0 ∨ (fiber X Y d).card = 1 := by omega
    rcases he with he | he
    · rw [card_eq_zero.mp he]; simp
    · obtain ⟨p,hp⟩ := card_eq_one.mp he
      rw [hp]; simp

theorem skew_lower (X Y : Finset ℤ) (h : T) :
    2*(X.card:ℝ)*Y.card - 2*(chars Y h * chars X h).re ≤
      (∫ t, ‖skew X Y h t‖^2) + 4*(repeatedMixed X Y).card := by
  have hm : ∀ p ∈ X ×ˢ Y, key p ∈ keys X Y := fun p hp => mem_image_of_mem _ hp
  have he : (4:ℝ)*(repeatedMixed X Y).card =
      ∑ p ∈ X ×ˢ Y, if 1 < mixed X Y (key p) then (4:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]; rfl
  rw [← amp_energy,skew_poly,parseval,he]
  have hsum := sum_le_sum (s := keys X Y) fun d _ => fiber_loss X Y h d
  unfold fiber at hsum
  rw [sum_add_distrib,sum_fiberwise_of_maps_to hm,sum_fiberwise_of_maps_to hm] at hsum
  exact hsum

theorem at_origin (X Y : Finset ℤ) (hc : C X = C Y) (hx : X.Nonempty) (hw : (W X Y).Nonempty)
    (hm : M X ≤ X.card^3) (hs : 32*(X.card + 2*X.card*(X \ Y).card + E X) ≤ X.card^2)
    (h : T) (hb : ∀ w ∈ W X Y, ‖w • h‖ ≤ 1/262144) : (X.card:ℝ)^2/2 ≤ ‖chars X h‖^2 := by
  have hrep := mixed_repeated_bound X Y
  rw [card_sdiff_comm (same_size hc).symm] at hrep
  have hr : 32*(repeatedMixed X Y).card ≤ X.card^2 := by omega
  have hr' : 32*((repeatedMixed X Y).card:ℝ) ≤ (X.card:ℝ)^2 := by exact_mod_cast hr
  have hl := skew_lower X Y h
  rw [← same_size hc] at hl
  have ht := Complex.re_le_norm (chars Y h * chars X h)
  rw [norm_mul,modulus_eq X Y hc,← sq] at ht
  linarith only [hr',hl,ht,skew_upper X Y hc hx hw h hb hm,sq_nonneg (X.card:ℝ)]

def move (X : Finset ℤ) (a : ℤ) := X.image (fun x => a+x)

theorem move_sdiff (X Y : Finset ℤ) (a : ℤ) : move X a \ move Y a = move (X \ Y) a := by
  unfold move
  exact (image_sdiff (f := fun x => a+x) X Y (fun _ _ h => add_left_cancel h)).symm

theorem move_card (X : Finset ℤ) (a : ℤ) : (move X a).card = X.card :=
  card_image_of_injective _ (fun _ _ h => add_left_cancel h)

theorem move_W (X Y : Finset ℤ) (a : ℤ) : W (move X a) (move Y a) = move (W X Y) a := by
  rw [W,move_sdiff,move_sdiff,W]
  unfold move
  rw [image_union]

theorem move_norm (X : Finset ℤ) (a : ℤ) (h : T) : ‖chars (move X a) h‖ = ‖chars X h‖ := by
  unfold chars move
  rw [sum_image (show Set.InjOn (fun x => a+x) (X : Set ℤ) from fun _ _ _ _ he => add_left_cancel he)]
  simp only [fourier_add,← mul_sum,norm_mul,char_norm,one_mul]

theorem B8_point (X Y : Finset ℤ) (hc : C X = C Y) (hx : X.Nonempty) (w₀ : ℤ) (hw : w₀ ∈ W X Y)
    (hm : M X ≤ X.card^3) (hs : 32*(X.card + 2*X.card*(X \ Y).card + E X) ≤ X.card^2)
    (h : T) (hb : ∀ w ∈ W X Y, ‖(w-w₀) • h‖ ≤ 1/262144) : (X.card:ℝ)^2/2 ≤ ‖chars X h‖^2 := by
  let a := -w₀
  have he : C (move X a) = C X := C_shift X a
  have hy : C (move Y a) = C Y := C_shift Y a
  have hw' : (W (move X a) (move Y a)).Nonempty := by
    rw [move_W]; exact (show (W X Y).Nonempty from ⟨_,hw⟩).image _
  have hb' (w : ℤ) (hw : w ∈ W (move X a) (move Y a)) : ‖w • h‖ ≤ 1/262144 := by
    rw [move_W] at hw
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    simpa [a,sub_eq_add_neg,add_comm] using hb j hj
  have hp := at_origin (move X a) (move Y a) (he.trans (hc.trans hy.symm)) (hx.image _) hw'
    (by rw [M_congr he,move_card]; exact hm)
    (by rw [move_card,move_sdiff,move_card,E_congr he]; exact hs) h hb'
  rwa [move_card,move_norm] at hp

def bohr (S : Finset ℤ) (w₀ : ℤ) : Set T := {h | ∀ w ∈ S, ‖(w-w₀) • h‖ ≤ 1/262144}

theorem closed_bohr (S : Finset ℤ) (w₀ : ℤ) : IsClosed (bohr S w₀) := by
  have he : bohr S w₀ = ⋂ w ∈ S, {h : T | ‖(w-w₀) • h‖ ≤ 1/262144} := by
    ext h; simp [bohr]
  rw [he]
  exact isClosed_iInter fun w => isClosed_iInter fun _ =>
    isClosed_le (continuous_const_smul (w-w₀)).norm continuous_const

theorem B8_volume (X Y : Finset ℤ) (hc : C X = C Y) (hx : X.Nonempty) (w₀ : ℤ) (hw : w₀ ∈ W X Y)
    (hm : M X ≤ X.card^3) (hs : 32*(X.card + 2*X.card*(X \ Y).card + E X) ≤ X.card^2) :
    volume.real (bohr (W X Y) w₀) ≤ 56 / (X.card:ℝ)^3 := by
  let S := bohr (W X Y) w₀
  have hS : MeasurableSet S := (closed_bohr _ _).measurableSet
  have hi := Littlewood.int_cont ((Littlewood.chars_cont X).norm.pow 6)
  have hn : (0:ℝ) < X.card := by exact_mod_cast Finset.card_pos.mpr hx
  have he (h : T) (hh : h ∈ S) : (X.card:ℝ)^6/8 ≤ ‖chars X h‖^6 := by
    have hl := B8_point X Y hc hx w₀ hw hm hs h hh
    linarith only [pow_le_pow_left₀ (by positivity) hl 3]
  have hbound : volume.real S * ((X.card:ℝ)^6/8) ≤ 7*(X.card:ℝ)^3 := by
    calc
      _ = ∫ _h in S, (X.card:ℝ)^6/8 := by rw [setIntegral_const,smul_eq_mul]
      _ ≤ ∫ h in S, ‖chars X h‖^6 := setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hS he
      _ ≤ ∫ h, ‖chars X h‖^6 := setIntegral_le_integral hi (Filter.Eventually.of_forall fun h => by positivity)
      _ ≤ _ := Moments.sixth_bound X hm
  change volume.real S ≤ _
  apply (le_div_iff₀ (by positivity : 0 < (X.card:ℝ)^3)).mpr
  apply le_of_mul_le_mul_right _ (pow_pos hn 3)
  linarith only [hbound]

end PhaseRecovery.Coherence
#print axioms PhaseRecovery.Coherence.skew_lower
#print axioms PhaseRecovery.Coherence.B8_point
#print axioms PhaseRecovery.Coherence.B8_volume