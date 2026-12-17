import Pilot.PhaseRecovery.FiberPower

open Finset MeasureTheory
noncomputable section
namespace PhaseRecovery.Box
open Torus Clip Coherence

def lift01 (x : T) : ℝ := (AddCircle.equivIco 1 0 x).val

theorem lift_mem (x : T) : 0 ≤ lift01 x ∧ lift01 x < 1 := by
  simpa only [lift01,zero_add,Set.mem_Ico] using (AddCircle.equivIco 1 0 x).property

theorem lift_spec (x : T) : (lift01 x : T) = x := (AddCircle.equivIco 1 0).symm_apply_apply x

def label (N : ℕ) (hN : 0 < N) (x : T) : Fin N :=
  ⟨⌊(N:ℝ)*lift01 x⌋₊, by
    apply (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg N) (lift_mem x).1)).mpr
    simpa only [mul_one] using mul_lt_mul_of_pos_left (lift_mem x).2 (by positivity : (0:ℝ) < N)⟩

theorem label_close {N : ℕ} {hN : 0 < N} (hn : 2 ≤ N) {x y : T} (he : label N hN x = label N hN y) :
    (N:ℝ)*‖x-y‖ ≤ 1 := by
  have h0 (z : T) : (↑(label N hN z).val:ℝ) ≤ (N:ℝ)*lift01 z :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (lift_mem _).1)
  have h1 (z : T) : (N:ℝ)*lift01 z < (↑(label N hN z).val:ℝ)+1 := Nat.lt_floor_add_one _
  have hx := h0 x
  have hx' := h1 x
  rw [he] at hx hx'
  have hb : (N:ℝ)*|lift01 x - lift01 y| ≤ 1 := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N),← abs_mul,abs_le]
    constructor <;> linarith [h0 y,h1 y]
  have ht : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hf : |lift01 x - lift01 y| ≤ |(1:ℝ)|/2 := by
    rw [abs_one]
    linarith [mul_le_mul_of_nonneg_right ht (abs_nonneg (lift01 x - lift01 y))]
  have hd := (AddCircle.norm_coe_eq_abs_iff 1 (x := lift01 x - lift01 y) one_ne_zero).mpr hf
  rw [AddCircle.coe_sub,lift_spec,lift_spec] at hd
  rwa [hd]

theorem translate_cover {I : Type*} [Fintype I] (L : T → I) (S : Set T) (hs : MeasurableSet S)
    (hc : ∀ x y, L x = L y → x-y ∈ S) : 1 ≤ (Fintype.card I:ℝ) * volume.real S := by
  classical
  have he (i : I) : ∃ y : T, ∀ x, L x = i → L y = i := by
    by_cases h : ∃ x, L x = i
    · obtain ⟨x,hx⟩ := h; exact ⟨x,fun _ _ => hx⟩
    · exact ⟨0, fun x hx => (h ⟨x,hx⟩).elim⟩
  choose c h using he
  let A := fun i => (fun x : T => x + -(c i)) ⁻¹' S
  have ha (i : I) : volume.real (A i) = volume.real S := by
    exact congrArg ENNReal.toReal ((measurePreserving_add_right (volume : Measure T) (-(c i))).measure_preimage hs.nullMeasurableSet)
  have hall : (⋃ i, A i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    refine Set.mem_iUnion.mpr ⟨L x,?_⟩
    change x + -c (L x) ∈ S
    rw [← sub_eq_add_neg]
    exact hc x (c (L x)) (h (L x) x rfl).symm
  have ht := measureReal_iUnion_fintype_le (μ := volume) A
  have h1 : (volume : Measure T).real Set.univ = 1 := by rw [volume_haar,measureReal_univ_eq_one]
  simpa only [hall,h1,ha,sum_const,card_univ,nsmul_eq_mul] using ht

variable {ι : Type*} [Fintype ι]

def Covers (W : Finset ℤ) (b : ℤ) (a : ι → ℤ) (L : ι → ℕ) : Prop :=
  ∀ w ∈ W, ∃ c : ι → ℤ, (∀ j, 0 ≤ c j ∧ c j < (L j:ℤ)) ∧ w = b + ∑ j, c j * a j

theorem differences {W : Finset ℤ} {b w₀ : ℤ} {a : ι → ℤ} {L : ι → ℕ}
    (hb : Covers W b a L) (hw : w₀ ∈ W) (w : ℤ) (h : w ∈ W) :
    ∃ d : ι → ℤ, (∀ j, |d j| ≤ (L j:ℤ)) ∧ w-w₀ = ∑ j, d j*a j := by
  obtain ⟨c,hc,he⟩ := hb w h
  obtain ⟨c₀,hc₀,he₀⟩ := hb w₀ hw
  refine ⟨fun j => c j - c₀ j,fun j => ?_,?_⟩
  · have h' := hc j
    have h₀ := hc₀ j
    change |c j - c₀ j| ≤ (L j:ℤ)
    rw [abs_le]; omega
  · simp only [he,he₀,sub_mul,sum_sub_distrib,add_sub_add_left_eq_sub]

theorem bohr_cover (W : Finset ℤ) (w₀ : ℤ) (a : ι → ℤ) (L : ι → ℕ)
    (hr : 0 < Fintype.card ι) (hl : ∀ j, 0 < L j)
    (hb : ∀ w ∈ W, ∃ d : ι → ℤ, (∀ j, |d j| ≤ (L j:ℤ)) ∧ w-w₀ = ∑ j, d j*a j) :
    1 ≤ (↑((Fintype.card ι * 262144)^Fintype.card ι * ∏ j, L j) : ℝ) * volume.real (bohr W w₀) := by
  classical
  let r := Fintype.card ι
  let N := fun j => r * 262144 * L j
  have hr' : 0 < r := hr
  have hn (j) : 2 ≤ N j := by
    have h1 := Nat.mul_le_mul_right 262144 hr'
    have h2 := Nat.mul_le_mul_left (r*262144) (hl j)
    unfold N; omega
  let lab := fun (x : T) (j : ι) => label (N j) (by have := hn j; omega) (a j • x)
  have he (x y : T) (h : lab x = lab y) : x-y ∈ bohr W w₀ := by
    intro w hw
    obtain ⟨d,hd,he⟩ := hb w hw
    rw [he,sum_smul]
    have hj (j : ι) : ‖(d j*a j) • (x-y)‖ ≤ 1 / ((r:ℝ)*262144) := by
      have hc := label_close (hn j) (congrFun h j)
      rw [← smul_sub] at hc
      have hd' : |(d j:ℝ)| ≤ (L j:ℝ) := by exact_mod_cast hd j
      rw [mul_smul]
      refine (norm_zsmul_le _ _).trans ?_
      rw [Int.norm_eq_abs]
      have hr0 : (0:ℝ)<r := by exact_mod_cast hr'
      apply (le_div_iff₀ (by positivity : 0 < (r:ℝ)*262144)).mpr
      unfold N at hc
      push_cast at hc
      linarith only [hc,mul_le_mul_of_nonneg_right hd' (show 0 ≤ (r:ℝ)*262144*‖a j • (x-y)‖ by positivity)]
    have hr0 : (0:ℝ)<r := by exact_mod_cast hr'
    refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => hj j).trans_eq ?_)
    rw [sum_const,card_univ,nsmul_eq_mul]
    change (r:ℝ)*(1/((r:ℝ)*262144)) = 1/262144
    field_simp
  have ht := translate_cover lab (bohr W w₀) (closed_bohr W w₀).measurableSet he
  simpa only [Fintype.card_pi,Fintype.card_fin,N,prod_mul_distrib,prod_const,card_univ,r,mul_pow] using ht

theorem volume_bound (X Y : Finset ℤ) (hc : C X = C Y) (hx : X.Nonempty)
    (w₀ : ℤ) (hw : w₀ ∈ W X Y) (hm : M X ≤ X.card^3)
    (hs : 32*(X.card + 2*X.card*(X \ Y).card + E X) ≤ X.card^2)
    (a : ι → ℤ) (L : ι → ℕ) (hr : 0 < Fintype.card ι) (hl : ∀ j, 0 < L j)
    (hb : ∀ w ∈ W X Y, ∃ d : ι → ℤ, (∀ j, |d j| ≤ (L j:ℤ)) ∧ w-w₀ = ∑ j, d j*a j) :
    X.card^3 ≤ 56 * ((Fintype.card ι * 262144)^Fintype.card ι * ∏ j, L j) := by
  have h := bohr_cover (W X Y) w₀ a L hr hl hb
  have h' := h.trans (mul_le_mul_of_nonneg_left (B8_volume X Y hc hx w₀ hw hm hs) (Nat.cast_nonneg _))
  have hn : (0:ℝ) < X.card := by exact_mod_cast Finset.card_pos.mpr hx
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (X.card:ℝ)^3),one_mul,mul_comm] at h'
  exact_mod_cast h'

theorem B8_box {r : ℕ} (X Y : Finset ℤ) (hc : C X = C Y) (hx : X.Nonempty)
    (hw : (W X Y).Nonempty) (hm : M X ≤ X.card^3)
    (hs : 32*(X.card + 2*X.card*(X \ Y).card + E X) ≤ X.card^2)
    (b : ℤ) (a : Fin r → ℤ) (L : Fin r → ℕ) (hr : 0 < r) (hl : ∀ j, 0 < L j)
    (hb : Covers (W X Y) b a L) :
    (X.card:ℝ)^3 / (56 * (1+(r:ℝ)/(1/262144))^r) ≤ ∏ j, (L j:ℝ) := by
  obtain ⟨w₀,hw⟩ := hw
  have he := volume_bound X Y hc hx w₀ hw hm hs a L (by simpa using hr) hl (differences hb hw)
  rw [Fintype.card_fin] at he
  have hh : (X.card:ℝ)^3 ≤ 56 * (((r:ℝ)*262144)^r * ∏ j, (L j:ℝ)) := by exact_mod_cast he
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 56 * (1+(r:ℝ)/(1/262144))^r)).mpr
  have hh' : (r:ℝ)*262144 ≤ 1+(r:ℝ)/(1/262144) := by norm_num; linarith
  refine hh.trans ?_
  rw [mul_comm (∏ j, (L j:ℝ)),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hh' r) (by positivity)) (by norm_num)

end PhaseRecovery.Box
#print axioms PhaseRecovery.Box.bohr_cover
#print axioms PhaseRecovery.Box.B8_box